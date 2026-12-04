import DigitSums.D5Rplus
import DigitSums.D5RDelta

/-!
# D5, Theorem `thm:e2c-Rplus` (Theorem R⁺: few runs between two free ends)

Paper (staged): `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/
prime_plus_integer_every_n.tex`, Section `sec:e2c-ends` (Theorem `thm:e2c-Rplus`, Lemma
`lem:e2c-collars`, Lemma `lem:e2c-moments`, and the proof that follows them).

The proof is a copy-and-adapt of the formalized proof of Theorem R (`TheoremR*.lean`), as
`D5RDelta` did for R_Δ, with the changes of the paper:

* the collar set `W` gains the free ends `{0,…,A-1}` and `{L-A,…,L-1}` (`InWplus`, `InCplus`
  of `D5FewRunsExt`, with `lemma_e2c_collars`);
* **Fourier norms.** A pattern on a block of consecutive positions is the indicator of an
  interval of residues, of norm `≤ m + 1` modulo `2^m` (`hasExp_interval`, `hasExp_block`); so
  the indicator of a class has norm `≤ (L+2)^{|W_mid|+2}` modulo `2^L`, and the pattern at
  `W_low` norm `≤ (L+2)^{|W_mid|+1}` modulo `2^{λ₀}`, where `W_mid = W ∩ [A, L-A)` has at most
  `r T` positions. (The paper: `(L+2)^{r₀+1}` and `(L+2)^{r₀}`, bounding a whole collar at once;
  the digit-by-digit bound for the collars costs only a fixed power of `L`.)
* **small frequencies** through `lem:e2c-moments` (`D5Rplus.moments_density`): the moment
  remainder carries the density `E P(V) = 2^{-|W_low|}` of the class, so that it sums over the
  `2^{|W|}` classes to `ψ(X)` times the remainder, not `2^{|W|}` times it.
* **summing over the patterns** with the density: `Σ_ϖ M_ϖ ≤ ψ(X)`.

Main results so far: see the report `notes/round4-2026-11-25/lean-ledger/reports/B9.md`.
-/

namespace DigitSums
namespace D5RplusThm

open Finset ArithmeticFunction

/-! ## Fourier norm of an interval of residues, and of a block pattern -/

/-- **An interval of residues**: the indicator of `c ≤ u mod 2^m < c + B` (`c + B ≤ 2^m`) has an
expansion modulo `2^m` of norm `≤ m + 1`. (The proof of `hasExp_bit`, for any interval.) -/
theorem hasExp_interval (m c B : ℕ) (hcB : c + B ≤ 2 ^ m) :
    HasExp (2 ^ m) (fun u => if c ≤ u % 2 ^ m ∧ u % 2 ^ m < c + B then (1 : ℂ) else 0)
      ((m : ℝ) + 1) := by
  set N := 2 ^ m with hNdef
  have hN : 0 < N := by positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℕ → ℂ := fun u => if c ≤ u % N ∧ u % N < c + B then (1 : ℂ) else 0 with hF
  set cc : ℕ → ℂ := fun h =>
    (1 / N : ℂ) * ∑ v ∈ range N, F v * ee (-((h : ℝ) * v / N)) with hcc
  refine ⟨cc, fun u => dft_inversion hN F (fun u => by simp only [hF, Nat.mod_mod]) u, ?_⟩
  have hsplit : ∀ h : ℕ, ∑ v ∈ range N, F v * ee (-((h : ℝ) * v / N)) =
      ∑ w ∈ range B, ee (-((h : ℝ) * (c + w) / N)) := by
    intro h
    rw [← sum_filter_add_sum_filter_not (range N) (fun v => c ≤ v ∧ v < c + B)]
    have h0 : ∑ v ∈ (range N).filter (fun v => ¬ (c ≤ v ∧ v < c + B)),
        F v * ee (-((h : ℝ) * v / N)) = 0 := sum_eq_zero fun v hv => by
      rw [mem_filter, mem_range] at hv
      have : F v = 0 := by
        simp only [hF, Nat.mod_eq_of_lt hv.1]; exact if_neg hv.2
      rw [this, zero_mul]
    rw [h0, add_zero]
    have hfilt : (range N).filter (fun v => c ≤ v ∧ v < c + B) = Ico c (c + B) := by
      ext v; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfilt, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    have : F (c + w) = 1 := by
      simp only [hF, Nat.mod_eq_of_lt (by omega : c + w < N)]
      exact if_pos ⟨by omega, by omega⟩
    rw [this, one_mul]; push_cast; ring_nf
  -- the coefficient at `h = 0`
  have hc0 : ‖cc 0‖ ≤ 1 := by
    rw [hcc]; dsimp only
    rw [hsplit]
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast]
    have hBN : (B : ℝ) ≤ N := by exact_mod_cast (by omega : B ≤ N)
    rw [div_mul_eq_mul_div, one_mul, div_le_one hNR]; exact hBN
  -- the coefficients at `0 < h < N`
  have hch : ∀ h ∈ Ico 1 N, ‖cc h‖ ≤ 1 / (2 * h) + 1 / (2 * ((N - h : ℕ) : ℝ)) := by
    intro h hh
    rw [mem_Ico] at hh
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh.1
    have hhN : (h : ℝ) < N := by exact_mod_cast hh.2
    set z := ee (-((h : ℝ) / N)) with hz
    have hzn : ‖z‖ = 1 := norm_ee _
    have hsin : 0 < Real.sin (Real.pi * (h / N)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have : (h : ℝ) / N < 1 := (div_lt_one hNR).2 hhN
        nlinarith [Real.pi_pos]
    have hz1 : ‖z - 1‖ = 2 * Real.sin (Real.pi * (h / N)) := by
      rw [hz, norm_ee_sub_one, show Real.pi * -((h : ℝ) / N) = -(Real.pi * (h / N)) by ring,
        Real.sin_neg, abs_neg, abs_of_pos hsin]
    have hz1' : z ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at hz1; linarith
    have hsum : ∑ w ∈ range B, ee (-((h : ℝ) * (c + w) / N)) =
        ee (-((h : ℝ) * c / N)) * ∑ w ∈ range B, z ^ w := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [hz, ← ee_mul_nat, ← ee_add]
      congr 1; ring
    have hcn : ‖cc h‖ ≤ 1 / (N * Real.sin (Real.pi * (h / N))) := by
      rw [hcc]; dsimp only
      rw [hsplit, hsum, norm_mul, norm_mul, norm_ee, one_mul]
      have hNC : ‖(1 / N : ℂ)‖ = 1 / N := by
        rw [norm_div, norm_one]; simp
      rw [hNC]
      calc 1 / (N : ℝ) * ‖∑ w ∈ range B, z ^ w‖ ≤ 1 / N * (2 / ‖z - 1‖) :=
            mul_le_mul_of_nonneg_left (norm_geom_le hzn hz1' B) (by positivity)
        _ = 1 / (N * Real.sin (Real.pi * (h / N))) := by rw [hz1]; field_simp
    refine hcn.trans ?_
    rcases le_or_gt (2 * h) N with h2 | h2
    · have hj := Real.mul_le_sin (x := Real.pi * (h / N)) (by positivity) (by
        have : (h : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR]; have : (2 * h : ℝ) ≤ N := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * (h : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        calc 2 * (h : ℝ) / N = 2 / Real.pi * (Real.pi * (h / N)) := by
              field_simp
          _ ≤ _ := hj
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * h) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * h : ℝ) = N * (2 * h / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by positivity
      linarith
    · have hk : ((N - h : ℕ) : ℝ) = N - h := by rw [Nat.cast_sub hh.2.le]
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have hrefl : Real.sin (Real.pi * (h / N)) =
          Real.sin (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
        rw [hk, show Real.pi * (((N : ℝ) - h) / N) = Real.pi - Real.pi * (h / N) by
          field_simp, Real.sin_pi_sub]
      have hj := Real.mul_le_sin (x := Real.pi * (((N - h : ℕ) : ℝ) / N)) (by positivity) (by
        have : ((N - h : ℕ) : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR, hk]; have : (N : ℝ) < 2 * h := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * ((N - h : ℕ) : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        rw [hrefl]
        calc 2 * ((N - h : ℕ) : ℝ) / N = 2 / Real.pi * (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
              field_simp
          _ ≤ _ := hj
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * ((N - h : ℕ) : ℝ)) = N * (2 * ((N - h : ℕ) : ℝ) / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * (h : ℝ)) := by positivity
      linarith
  have hrefl : ∑ h ∈ Ico 1 N, (1 / (2 * ((N - h : ℕ) : ℝ))) =
      ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ))) := by
    have := sum_Ico_reflect (fun k : ℕ => (1 / (2 * (k : ℝ)))) 1 (m := N) (n := N) (by omega)
    rw [this, show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega]
  have hharm := harmonic_dyadic m
  rw [← hNdef] at hharm
  calc ∑ h ∈ range N, ‖cc h‖ = ‖cc 0‖ + ∑ h ∈ Ico 1 N, ‖cc h‖ := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN]
    _ ≤ 1 + ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ)) + 1 / (2 * ((N - h : ℕ) : ℝ))) := by
        gcongr with h hh; exact hch h hh
    _ = 1 + ∑ h ∈ Ico 1 N, (1 / (h : ℝ)) := by
        rw [sum_add_distrib, hrefl, ← sum_add_distrib]
        congr 1; refine sum_congr rfl fun h _ => ?_; ring
    _ ≤ (m : ℝ) + 1 := by linarith

/-- The digits of `u` at `a, …, a+k-1` are those of `v` exactly when `u mod 2^{a+k}` lies in the
interval `[2^a q, 2^a q + 2^a)`, `q = ⌊(v mod 2^{a+k})/2^a⌋`. -/
theorem block_iff (u v a k : ℕ) :
    (∀ i ∈ Ico a (a + k), bit u i = bit v i) ↔
      (2 ^ a * ((v % 2 ^ (a + k)) / 2 ^ a) ≤ u % 2 ^ (a + k) ∧
        u % 2 ^ (a + k) < 2 ^ a * ((v % 2 ^ (a + k)) / 2 ^ a) + 2 ^ a) := by
  have hp : (0 : ℕ) < 2 ^ a := by positivity
  have hdiv : ∀ x, x % 2 ^ (a + k) / 2 ^ a = x / 2 ^ a % 2 ^ k := fun x => by
    rw [pow_add, Nat.mod_mul_right_div_self]
  have hbits : (∀ i ∈ Ico a (a + k), bit u i = bit v i) ↔
      u / 2 ^ a % 2 ^ k = v / 2 ^ a % 2 ^ k := by
    constructor
    · intro h
      rw [mod_two_pow_eq_sum, mod_two_pow_eq_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [bit_div_two_pow, bit_div_two_pow, h (a + i) (mem_Ico.2 ⟨by omega, by omega⟩)]
    · intro h i hi
      rw [mem_Ico] at hi
      have := congrArg (fun x => bit x (i - a)) h
      rw [bit_mod_two_pow (by omega), bit_mod_two_pow (by omega), bit_div_two_pow,
        bit_div_two_pow, Nat.add_sub_cancel' hi.1] at this
      exact this
  rw [hbits, ← hdiv, ← hdiv]
  set x := u % 2 ^ (a + k)
  set q := v % 2 ^ (a + k) / 2 ^ a
  constructor
  · intro h
    rw [← h]
    have e1 := Nat.div_add_mod x (2 ^ a)
    have e2 := Nat.mod_lt x hp
    generalize 2 ^ a * (x / 2 ^ a) = P at e1 ⊢
    omega
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1) (by
      rw [Nat.succ_mul, mul_comm]; exact h2)

/-- **A pattern on a block of consecutive positions** `a, …, a+k-1` has an expansion modulo
`2^{a+k}` of norm `≤ a + k + 1` (the paper's "the indicator of a pattern … has norm at most
`L + 2`"). -/
theorem hasExp_block (v a k : ℕ) :
    HasExp (2 ^ (a + k)) (fun u => ∏ i ∈ Ico a (a + k), (if bit u i = bit v i then (1 : ℂ) else 0))
      (((a + k : ℕ) : ℝ) + 1) := by
  have hq : 2 ^ a * ((v % 2 ^ (a + k)) / 2 ^ a) + 2 ^ a ≤ 2 ^ (a + k) := by
    have h1 : v % 2 ^ (a + k) / 2 ^ a < 2 ^ k := by
      rw [pow_add, Nat.mod_mul_right_div_self]; exact Nat.mod_lt _ (by positivity)
    calc 2 ^ a * ((v % 2 ^ (a + k)) / 2 ^ a) + 2 ^ a =
          2 ^ a * ((v % 2 ^ (a + k)) / 2 ^ a + 1) := by ring
      _ ≤ 2 ^ a * 2 ^ k := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (a + k) := (pow_add 2 a k).symm
  refine (hasExp_interval (a + k) _ _ hq).congr fun u => ?_
  rw [prod_boole]
  by_cases h : ∀ i ∈ Ico a (a + k), bit u i = bit v i
  · rw [if_pos ((block_iff u v a k).1 h), if_pos h]
  · rw [if_neg (fun h' => h ((block_iff u v a k).2 h')), if_neg h]

/-! ## Pattern classes with free ends (Section `sec:e2c-ends`, "Collars")

`Wset n L A T` is the set `W` below `L` (the `A` lowest positions, the collars `K_i` of the runs of
`M = {A, …, L-A-1}`, the `A` highest positions); `key n L A T u` is the pattern of `u` at `W`. The
lemmas are those of `TheoremRPatterns`/`TheoremR` with `InW`, `InC`, `lemma_collars` replaced by
`InWplus`, `InCplus`, `lemma_e2c_collars`. -/

open Classical in
/-- The positions `W` below `L` (with free ends). -/
noncomputable def Wset (n L A T : ℕ) : Finset ℕ := (range L).filter (fun j => InWplus n L A T j)

open Classical in
/-- The pattern of `u`: its digits at `W`. -/
noncomputable def key (n L A T u : ℕ) : ℕ → ℕ :=
  fun j => if j ∈ Wset n L A T then bit u j else 0

/-- Agreeing on `W`. -/
def AgreeW (n L A T u u' : ℕ) : Prop := ∀ j < L, InWplus n L A T j → bit u' j = bit u j

open Classical in
/-- `A(ϖ) = Σ_{j ∈ W, j < L, j stuck} (2 ε_j(u) - 1)`. -/
noncomputable def Aw (n L A T u : ℕ) : ℤ :=
  ∑ j ∈ (range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j),
    (2 * (bit u j : ℤ) - 1)

open Classical in
/-- **(D⁺)** (`eq:e2c-D`): for `u ∈ 𝒞`, `u ≤ n < 2^L`:
`s(u) - s(n - u) = A(u) + Σ_{j < L, j ∉ W} (2 ε_j(u) - 1)`. -/
theorem D_on_class {n L A T u : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hun : u ≤ n)
    (hC : InCplus n L A T u) :
    (s u : ℤ) - s (n - u) =
      Aw n L A T u + ∑ j ∈ (range L).filter (fun j => ¬ InWplus n L A T j),
        (2 * (bit u j : ℤ) - 1) := by
  rw [chain_b hu hn hun, Aw]
  rw [← sum_filter_add_sum_filter_not ((range L).filter (fun j => carry n u j ≠ bit n j))
    (fun j => InWplus n L A T j)]
  congr 1
  · congr 1; ext j; simp only [mem_filter]; tauto
  · congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, (lemma_e2c_collars hC).1 j h1 h3⟩, h3⟩

/-- Membership in `𝒞` depends only on the digits at `W`. -/
theorem InC_congr {n L A T u u' : ℕ} (hC : InCplus n L A T u) (hag : AgreeW n L A T u u') :
    InCplus n L A T u' := by
  intro k hk hkT hrun
  obtain ⟨i, hi1, hi2, hi3⟩ := hC k hk hkT hrun
  refine ⟨i, hi1, hi2, ?_⟩
  have hW : InWplus n L A T i :=
    Or.inr (Or.inr ⟨k, hk, hi1, hi2, fun i' h1 h2 => hrun i' h1 (by omega)⟩)
  rw [hag i (by omega) hW]
  exact hi3

/-- `A` depends only on the digits at `W` (on `𝒞`). -/
theorem A_congr {n L A T u u' : ℕ} (hC : InCplus n L A T u) (hag : AgreeW n L A T u u') :
    Aw n L A T u' = Aw n L A T u := by
  classical
  have hcar := (lemma_e2c_collars hC).2 u' hag
  unfold Aw
  have hset : (range L).filter (fun j => InWplus n L A T j ∧ carry n u' j ≠ bit n j) =
      (range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [← hcar j h1.le]⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [hcar j h1.le]⟩
  rw [hset]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_filter, mem_range] at hj
  rw [hag j hj.1 hj.2.1]

/-- `u ≤ n` depends only on the digits at `W` (on `𝒞`, for `u, u' < 2^L`). -/
theorem le_congr {n L A T u u' : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hu' : u' < 2 ^ L)
    (hC : InCplus n L A T u) (hag : AgreeW n L A T u u') : u' ≤ n ↔ u ≤ n := by
  rw [chain_a_le_iff hu' hn, chain_a_le_iff hu hn, (lemma_e2c_collars hC).2 u' hag L le_rfl]

open Classical in
/-- (D⁺), second form: `s(u) - s(n - u) = c + 2 s(u)` with `c` constant on the class. -/
theorem D_eq_const_add {n L A T u : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hun : u ≤ n)
    (hC : InCplus n L A T u) :
    (s u : ℤ) - s (n - u) = (Aw n L A T u -
      2 * ∑ j ∈ (range L).filter (fun j => InWplus n L A T j), (bit u j : ℤ) -
      (L - ((range L).filter (fun j => InWplus n L A T j)).card : ℤ)) + 2 * s u := by
  rw [D_on_class hn hu hun hC]
  have hs : (s u : ℤ) = ∑ j ∈ range L, (bit u j : ℤ) := by
    rw [s_eq_sum_bit hu]; push_cast; rfl
  have hsplit := sum_filter_add_sum_filter_not (range L) (fun j => InWplus n L A T j)
    (fun j => (bit u j : ℤ))
  have hcard := card_filter_add_card_filter_not (s := range L) (fun j => InWplus n L A T j)
  rw [card_range] at hcard
  have hnot : ∑ j ∈ (range L).filter (fun j => ¬ InWplus n L A T j), (2 * (bit u j : ℤ) - 1) =
      2 * ∑ j ∈ (range L).filter (fun j => ¬ InWplus n L A T j), (bit u j : ℤ) -
        ((range L).filter (fun j => ¬ InWplus n L A T j)).card := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [hnot, hs, ← hsplit]
  have : (((range L).filter (fun j => ¬ InWplus n L A T j)).card : ℤ) =
      L - ((range L).filter (fun j => InWplus n L A T j)).card := by
    have : (((range L).filter (fun j => InWplus n L A T j)).card : ℤ) +
        ((range L).filter (fun j => ¬ InWplus n L A T j)).card = L := by exact_mod_cast hcard
    linarith
  rw [this]
  ring

open Classical in
/-- The constant of `D_eq_const_add` is the same on the class. -/
theorem const_congr {n L A T u u' : ℕ} (hag : AgreeW n L A T u u') :
    ∑ j ∈ (range L).filter (fun j => InWplus n L A T j), (bit u' j : ℤ) =
      ∑ j ∈ (range L).filter (fun j => InWplus n L A T j), (bit u j : ℤ) := by
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter, mem_range] at hj
  rw [hag j hj.1 hj.2]

open Classical in
/-- `|A(u)| ≤ |W|`. -/
theorem abs_Aw_le (n L A T u : ℕ) :
    |Aw n L A T u| ≤ ((range L).filter (fun j => InWplus n L A T j)).card := by
  unfold Aw
  calc |∑ j ∈ (range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j),
        (2 * (bit u j : ℤ) - 1)|
      ≤ ∑ j ∈ (range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j),
          |2 * (bit u j : ℤ) - 1| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ (range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j), (1 : ℤ) := by
        refine sum_congr rfl fun j _ => ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with h | h <;> rw [h] <;>
          norm_num
    _ = ((range L).filter (fun j => InWplus n L A T j ∧ carry n u j ≠ bit n j)).card := by simp
    _ ≤ ((range L).filter (fun j => InWplus n L A T j)).card := by
        exact_mod_cast card_le_card (fun j hj => by
          simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)

theorem key_eq_iff {n L A T u u' : ℕ} :
    key n L A T u' = key n L A T u ↔ ∀ j ∈ Wset n L A T, bit u' j = bit u j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simp only [key, if_pos hj] at this
    exact this
  · intro h
    funext j
    simp only [key]
    split_ifs with hj
    · exact h j hj
    · rfl

theorem key_agree {n L A T u u' : ℕ} (h : key n L A T u' = key n L A T u) :
    AgreeW n L A T u u' := by
  intro j hj hW
  have hjW : j ∈ Wset n L A T := by
    classical
    simp only [Wset, mem_filter, mem_range]; exact ⟨hj, hW⟩
  exact key_eq_iff.1 h j hjW

theorem zero_mem_Wset {n L A T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) : 0 ∈ Wset n L A T := by
  classical
  simp only [Wset, mem_filter, mem_range]
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos A with h0 | h0
  · exact Or.inr (Or.inr ⟨0, Or.inl h0.symm, le_rfl, by omega, fun i h1 h2 => by
      rw [show i = 0 by omega]⟩)
  · exact Or.inl h0

/-- Members of the class of an odd `u₀` are odd. -/
theorem odd_of_key {n L A T u u₀ : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hodd : u₀ % 2 = 1)
    (h : key n L A T u = key n L A T u₀) : u % 2 = 1 := by
  have := key_eq_iff.1 h 0 (zero_mem_Wset hL hT)
  rw [bit_zero_eq_mod, bit_zero_eq_mod] at this
  omega

/-- On the class of a good `u₀` (in `𝒞`, `u₀ ≤ n`), every `u < 2^L` is in `𝒞`, `u ≤ n`, and
`s(u) - s(n - u) = c₀ + 2 s(u)` with the constant of `u₀`. -/
theorem class_facts {n L A T u u₀ : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L)
    (hu₀ : u₀ < 2 ^ L) (hu₀n : u₀ ≤ n) (hC : InCplus n L A T u₀)
    (h : key n L A T u = key n L A T u₀) :
    InCplus n L A T u ∧ u ≤ n ∧ (s u : ℤ) - s (n - u) = (Aw n L A T u₀ -
      2 * ∑ j ∈ Wset n L A T, (bit u₀ j : ℤ) - (L - (Wset n L A T).card : ℤ)) + 2 * s u := by
  classical
  have hag := key_agree h
  have hCu := InC_congr hC hag
  have hun : u ≤ n := (le_congr hn hu₀ hu hC hag).2 hu₀n
  refine ⟨hCu, hun, ?_⟩
  have hD := D_eq_const_add hn hu hun hCu
  rw [hD, A_congr hC hag]
  have hc := const_congr (L := L) (A := A) (T := T) (n := n) hag
  simp only [Wset] at hc ⊢
  rw [hc]

/-! ### The positions: `W = {0} ∪ W_low ∪ W_top`, `I′`, `O` -/

open Classical in
/-- `W_low = W ∩ [1, λ₀)`. -/
noncomputable def Wlow (n L A T lam0 : ℕ) : Finset ℕ :=
  (Wset n L A T).filter (fun j => 1 ≤ j ∧ j < lam0)

open Classical in
/-- `W_top = W ∩ [L - q₀, L)`. -/
noncomputable def Wtop (n L A T q₀ : ℕ) : Finset ℕ :=
  (Wset n L A T).filter (fun j => L - q₀ ≤ j)

open Classical in
/-- `I′ = [μ, λ₀) \ W`. -/
noncomputable def Iset (n L A T μ lam0 : ℕ) : Finset ℕ :=
  (Ico μ lam0).filter (fun j => ¬ InWplus n L A T j)

/-- `O = [0, L) \ (W ∪ I′)`. -/
noncomputable def Oset (n L A T μ lam0 : ℕ) : Finset ℕ :=
  range L \ (Wset n L A T ∪ Iset n L A T μ lam0)

theorem Iset_sub {n L A T μ lam0 : ℕ} (hμ : 1 ≤ μ) : Iset n L A T μ lam0 ⊆ Ico 1 lam0 := by
  classical
  intro j hj
  simp only [Iset, mem_filter, mem_Ico] at hj ⊢
  omega

theorem Wlow_sub {n L A T lam0 : ℕ} : Wlow n L A T lam0 ⊆ Ico 1 lam0 := by
  classical
  intro j hj
  simp only [Wlow, mem_filter, mem_Ico] at hj ⊢
  exact hj.2

theorem disjoint_Wlow_Iset {n L A T μ lam0 : ℕ} :
    Disjoint (Wlow n L A T lam0) (Iset n L A T μ lam0) := by
  classical
  rw [disjoint_left]
  intro j hj hj'
  simp only [Wlow, Wset, Iset, mem_filter] at hj hj'
  exact hj'.2 hj.1.2

theorem card_Oset_le {n L A T μ lam0 : ℕ} (hlam : lam0 + μ = L) :
    (Oset n L A T μ lam0).card ≤ 2 * μ := by
  classical
  have hsub : Oset n L A T μ lam0 ⊆ range μ ∪ Ico lam0 L := by
    intro j hj
    simp only [Oset, mem_sdiff, mem_union, mem_range, Iset, mem_filter, mem_Ico, Wset] at hj ⊢
    by_contra h
    push Not at h
    exact hj.2 (Or.inr ⟨⟨by omega, by omega⟩, fun hW => hj.2 (Or.inl ⟨hj.1, hW⟩)⟩)
  calc (Oset n L A T μ lam0).card ≤ (range μ ∪ Ico lam0 L).card := card_le_card hsub
    _ ≤ (range μ).card + (Ico lam0 L).card := card_union_le _ _
    _ = 2 * μ := by rw [card_range, Nat.card_Ico]; omega

/-- The partition `range L = W ∪ I′ ∪ O`. -/
theorem partition_WIO {n L A T μ lam0 : ℕ} (hlam : lam0 ≤ L) :
    Wset n L A T ∪ Iset n L A T μ lam0 ∪ Oset n L A T μ lam0 = range L ∧
    Disjoint (Wset n L A T) (Iset n L A T μ lam0) ∧
    Disjoint (Wset n L A T) (Oset n L A T μ lam0) ∧
    Disjoint (Iset n L A T μ lam0) (Oset n L A T μ lam0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : Wset n L A T ∪ Iset n L A T μ lam0 ⊆ range L := by
      intro j hj
      simp only [mem_union, Wset, Iset, mem_filter, mem_range, mem_Ico] at hj ⊢
      omega
    rw [Oset, union_sdiff_of_subset hsub]
  · rw [disjoint_left]
    intro j hj hj'
    simp only [Wset, Iset, mem_filter] at hj hj'
    exact hj'.2 hj.2
  · rw [Oset]; exact disjoint_sdiff_self_right.mono_left subset_union_left
  · rw [Oset]; exact disjoint_sdiff_self_right.mono_left subset_union_right

/-- The class of an odd `u₀` is described by the oddness bit, `W_low` and `W_top`, when every
position of `W` lies below `λ₀ = L - μ` or at the top. -/
theorem key_iff_parts {n L A T μ q₀ u u₀ : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hodd : u₀ % 2 = 1)
    (hsplit : ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j) :
    key n L A T u = key n L A T u₀ ↔ (u % 2 = 1 ∧
      (∀ j ∈ Wlow n L A T (L - μ), bit u j = bit u₀ j) ∧
      (∀ j ∈ Wtop n L A T q₀, bit u j = bit u₀ j)) := by
  classical
  constructor
  · intro h
    have hag := key_eq_iff.1 h
    refine ⟨odd_of_key hL hT hodd h, fun j hj => hag j (mem_filter.1 hj).1,
      fun j hj => hag j (mem_filter.1 hj).1⟩
  · rintro ⟨h0, hlow, htop⟩
    rw [key_eq_iff]
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [bit_zero_eq_mod, bit_zero_eq_mod, h0, hodd]
    · have hW := (mem_filter.1 hj).2
      have hjL := mem_range.1 (mem_filter.1 hj).1
      rcases hsplit j hjL hW with hlo | hhi
      · exact hlow j (mem_filter.2 ⟨hj, hjpos, hlo⟩)
      · exact htop j (mem_filter.2 ⟨hj, hhi⟩)

open Classical in
/-- `W_mid = W ∩ [A, L - A)`: the collar positions of the runs of `M`. -/
noncomputable def Wmid (n L A T : ℕ) : Finset ℕ := (Ico A (L - A)).filter (fun j => InWplus n L A T j)

open Classical in
/-- `|W_mid| ≤ r T`, `r` the number of runs of `M = {A, …, L-A-1}`. -/
theorem card_Wmid_le (n L A T : ℕ) :
    (Wmid n L A T).card ≤
      ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card * T := by
  have key : Wmid n L A T ⊆
      ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).biUnion
        (fun k => Ico k (k + T)) := by
    intro j hj
    simp only [Wmid, mem_filter, mem_Ico] at hj
    obtain ⟨⟨hAj, hjL⟩, hW⟩ := hj
    rcases hW with h | h | ⟨k, hk, hkj, hjk, -⟩
    · omega
    · omega
    · rw [mem_biUnion]
      exact ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), hk, by omega⟩, mem_Ico.2 ⟨hkj, hjk⟩⟩
  calc (Wmid n L A T).card
      ≤ (((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).biUnion
          (fun k => Ico k (k + T))).card := card_le_card key
    _ ≤ ∑ k ∈ (range L).filter (fun k => IsRunStartA n A k ∧ k < L - A), (Ico k (k + T)).card :=
        card_biUnion_le
    _ = _ := by
        rw [sum_congr rfl fun k _ => by rw [Nat.card_Ico, Nat.add_sub_cancel_left], sum_const,
          smul_eq_mul]

open Classical in
/-- `W = [0, A) ∪ W_mid ∪ [L - A, L)` (for `2A ≤ L`), a disjoint union. -/
theorem Wset_eq {n L A T : ℕ} (hAL : 2 * A ≤ L) :
    Wset n L A T = range A ∪ Wmid n L A T ∪ Ico (L - A) L := by
  ext j
  simp only [Wset, Wmid, mem_filter, mem_range, mem_union, mem_Ico]
  constructor
  · rintro ⟨hjL, hW⟩
    by_cases h1 : j < A
    · exact Or.inl (Or.inl h1)
    by_cases h2 : L - A ≤ j
    · exact Or.inr ⟨h2, hjL⟩
    exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hW⟩)
  · rintro ((h | ⟨⟨h1, h2⟩, hW⟩) | ⟨h1, h2⟩)
    · exact ⟨by omega, Or.inl h⟩
    · exact ⟨by omega, hW⟩
    · exact ⟨h2, Or.inr (Or.inl h1)⟩

theorem card_Wset_le {n L A T : ℕ} (hAL : 2 * A ≤ L) :
    (Wset n L A T).card ≤ 2 * A + (Wmid n L A T).card := by
  rw [Wset_eq hAL]
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le (range A) (Wmid n L A T)
  rw [card_range] at h1
  have h2 : (Ico (L - A) L).card = A := by rw [Nat.card_Ico]; omega
  omega

/-! ### Fourier norms of the classes (proof of `thm:e2c-Rplus`, "Fourier norms") -/

/-- A pattern on the positions `a ≤ i < b` has an expansion modulo `2^b` of norm `≤ b + 1`. -/
theorem hasExp_Ico (v a b : ℕ) :
    HasExp (2 ^ b) (fun u => ∏ i ∈ Ico a b, (if bit u i = bit v i then (1 : ℂ) else 0))
      ((b : ℝ) + 1) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hasExp_block v a k
  · rw [Ico_eq_empty_of_le hab.le]
    simp only [prod_empty]
    refine (HasExp.const (by positivity) (1 : ℂ)).mono ?_
    rw [norm_one]; have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith

open Classical in
/-- **The indicator of a class** has an expansion modulo `2^L` of norm `≤ (L+2)^{|W_mid|+2}`
(the paper: `(L+2)^{r₀+1}`): the block `[0, A)` has norm `≤ A + 1`, the block `[L-A, L)` norm
`≤ L + 1`, and each collar digit norm `≤ L + 2`. -/
theorem hasExp_class {n L A T : ℕ} (hAL : 2 * A ≤ L) (u₀ : ℕ) :
    HasExp (2 ^ L) (fun u => if key n L A T u = key n L A T u₀ then (1 : ℂ) else 0)
      (((L : ℝ) + 2) ^ ((Wmid n L A T).card + 2)) := by
  set f : ℕ → ℕ → ℂ := fun u i => if bit u i = bit u₀ i then (1 : ℂ) else 0 with hf
  have hN : 0 < 2 ^ L := by positivity
  have h1 : HasExp (2 ^ L) (fun u => ∏ i ∈ Ico 0 A, f u i) ((A : ℝ) + 1) :=
    (hasExp_Ico u₀ 0 A).lift_pow (by omega)
  have h2 : HasExp (2 ^ L) (fun u => ∏ i ∈ Wmid n L A T, f u i)
      (((L : ℝ) + 2) ^ (Wmid n L A T).card) :=
    hasExp_pattern (b := L) (S := Wmid n L A T) (fun j hj => by
      simp only [Wmid, mem_filter, mem_Ico] at hj; omega) (bit u₀) (bit_le_one u₀)
  have h3 : HasExp (2 ^ L) (fun u => ∏ i ∈ Ico (L - A) L, f u i) ((L : ℝ) + 1) :=
    hasExp_Ico u₀ (L - A) L
  have h123 := (h1.mul hN h2).mul hN h3
  refine (h123.congr fun u => ?_).mono ?_
  · have hd1 : Disjoint (Ico 0 A) (Wmid n L A T) := by
      rw [disjoint_left]; intro j hj hj'
      simp only [Wmid, mem_filter, mem_Ico] at hj hj'; omega
    have hd2 : Disjoint (Ico 0 A ∪ Wmid n L A T) (Ico (L - A) L) := by
      rw [disjoint_left]; intro j hj hj'
      simp only [mem_union, Wmid, mem_filter, mem_Ico] at hj hj'; omega
    rw [← prod_union hd1, ← prod_union hd2, ← range_eq_Ico, ← Wset_eq hAL, hf, prod_boole]
    by_cases hk : key n L A T u = key n L A T u₀
    · rw [if_pos (key_eq_iff.1 hk), if_pos hk]
    · rw [if_neg (fun h => hk (key_eq_iff.2 h)), if_neg hk]
  · have hA : (A : ℝ) + 1 ≤ (L : ℝ) + 2 := by
      have : (A : ℝ) ≤ L := by exact_mod_cast (by omega : A ≤ L)
      linarith
    have hL : (L : ℝ) + 1 ≤ (L : ℝ) + 2 := by linarith
    have hp : (0 : ℝ) ≤ ((L : ℝ) + 2) ^ (Wmid n L A T).card := by positivity
    calc ((A : ℝ) + 1) * ((L : ℝ) + 2) ^ (Wmid n L A T).card * ((L : ℝ) + 1)
        ≤ ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ (Wmid n L A T).card * ((L : ℝ) + 2) := by
          gcongr
      _ = ((L : ℝ) + 2) ^ ((Wmid n L A T).card + 2) := by ring

open Classical in
/-- `W_low = [1, A) ∪ (W_mid ∩ [1, λ₀))` when `A ≤ λ₀ ≤ L - A`. -/
theorem Wlow_eq {n L A T lam0 : ℕ} (hA : A ≤ lam0) (hlam : lam0 ≤ L - A) :
    Wlow n L A T lam0 = Ico 1 A ∪ (Wmid n L A T).filter (fun j => 1 ≤ j ∧ j < lam0) := by
  ext j
  simp only [Wlow, Wset, Wmid, mem_filter, mem_range, mem_union, mem_Ico]
  constructor
  · rintro ⟨⟨hjL, hW⟩, h1, h2⟩
    by_cases hjA : j < A
    · exact Or.inl ⟨h1, hjA⟩
    · exact Or.inr ⟨⟨⟨by omega, by omega⟩, hW⟩, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, hW⟩, h3, h4⟩)
    · exact ⟨⟨by omega, Or.inl h2⟩, h1, by omega⟩
    · exact ⟨⟨by omega, hW⟩, h3, h4⟩

open Classical in
/-- **The pattern at `W_low`** (the function `P_ϖ` of the proof) has an expansion modulo `2^{λ₀}` of
norm `≤ (L+2)^{|W_mid|+1}` (the paper: `(L+2)^{r₀}`), when `A ≤ λ₀ ≤ L - A`. -/
theorem hasExp_Plow {n L A T lam0 : ℕ} (hA : A ≤ lam0) (hlam : lam0 ≤ L - A) (ϖ : ℕ → ℕ)
    (hϖ : ∀ j, ϖ j ≤ 1) (u₀ : ℕ) (hu₀ : ∀ j, ϖ j = bit u₀ j) :
    HasExp (2 ^ lam0) (fun u => ((∏ j ∈ Wlow n L A T lam0,
        (fun j b => if b = ϖ j then (1 : ℝ) else 0) j (bit u j) : ℝ) : ℂ))
      (((L : ℝ) + 2) ^ ((Wmid n L A T).card + 1)) := by
  set f : ℕ → ℕ → ℂ := fun u i => if bit u i = bit u₀ i then (1 : ℂ) else 0 with hf
  have hN : 0 < 2 ^ lam0 := by positivity
  set S := (Wmid n L A T).filter (fun j => 1 ≤ j ∧ j < lam0) with hS
  have h1 : HasExp (2 ^ lam0) (fun u => ∏ i ∈ Ico 1 A, f u i) ((A : ℝ) + 1) :=
    (hasExp_Ico u₀ 1 A).lift_pow hA
  have h2 : HasExp (2 ^ lam0) (fun u => ∏ i ∈ S, f u i) (((lam0 : ℝ) + 2) ^ S.card) :=
    hasExp_pattern (b := lam0) (S := S) (fun j hj => by
      simp only [hS, mem_filter] at hj; exact hj.2.2) (bit u₀) (bit_le_one u₀)
  have h12 := h1.mul hN h2
  refine (h12.congr fun u => ?_).mono ?_
  · have hd : Disjoint (Ico 1 A) S := by
      rw [disjoint_left]; intro j hj hj'
      simp only [hS, Wmid, mem_filter, mem_Ico] at hj hj'; omega
    rw [← prod_union hd, ← Wlow_eq hA hlam, Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [hf]; dsimp only
    rw [hu₀ j]
    split_ifs <;> simp
  · have hAL : (A : ℝ) + 1 ≤ (L : ℝ) + 2 := by
      have : (A : ℝ) ≤ L := by exact_mod_cast (by omega : A ≤ L)
      linarith
    have hlamL : (lam0 : ℝ) + 2 ≤ (L : ℝ) + 2 := by
      have : (lam0 : ℝ) ≤ L := by exact_mod_cast (by omega : lam0 ≤ L)
      linarith
    have hSc : S.card ≤ (Wmid n L A T).card := card_le_card (filter_subset _ _)
    calc ((A : ℝ) + 1) * ((lam0 : ℝ) + 2) ^ S.card ≤ ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ S.card := by
          gcongr
      _ ≤ ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ (Wmid n L A T).card := by
          gcongr
          · linarith
      _ = ((L : ℝ) + 2) ^ ((Wmid n L A T).card + 1) := by ring

/-! ### Small frequencies on a class, with the density (Lemma `lem:e2c-moments`) -/

open Classical in
/-- **The small frequencies on a class, with the density of the class** (proof of
`thm:e2c-Rplus`, "Small frequencies": Lemma `lem:e2c-moments` with `P = P_ϖ` on each `J_τ`).
The copy of `small_freq_class` (Theorem R) with `moments` replaced by
`D5Rplus.moments_density` and the norm `M_P` of the pattern at `W_low` a parameter: the moment
remainder now carries the factor `E P_ϖ(V) = 2^{-|W_low|}`. -/
theorem small_freq_class_density {L q₀ lam0 : ℕ} (hq : q₀ ≤ L) (hlam : 1 ≤ lam0) {B : ℝ}
    (hB : 0 ≤ B)
    (hT : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ L → ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    {Wlow Wtop I : Finset ℕ} (hWlow : Wlow ⊆ Ico 1 lam0) (hI : I ⊆ Ico 1 lam0)
    (hdisj : Disjoint Wlow I) (hWtop : ∀ j ∈ Wtop, L - q₀ ≤ j) (ϖ : ℕ → ℕ)
    (hϖ : ∀ j, ϖ j ≤ 1) {MP : ℝ}
    (hMP : HasExp (2 ^ lam0) (fun u => ((∏ j ∈ Wlow,
        (fun j b => if b = ϖ j then (1 : ℝ) else 0) j (bit u j) : ℝ) : ℂ)) MP)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧ (∀ j ∈ Wlow, bit u j = ϖ j) ∧
          (∀ j ∈ Wtop, bit u j = ϖ j)),
        (Λ u : ℂ) * ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2)) -
      ((1 / 2 ^ Wlow.card * Real.cos (Real.pi * θ) ^ I.card *
        ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) : ℝ) : ℂ)‖ ≤
      2 ^ q₀ * (MP *
          (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k.factorial) * B +
        MP * ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K).factorial) * B) +
      4 * (1 / 2 ^ Wlow.card) * ((2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) *
        ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) +
      L * Real.log 2 := by
  set Bq := 2 ^ (L - q₀) with hBq
  set J : ℕ → Finset ℕ := fun τ => Ioc (τ * Bq - 1) ((τ + 1) * Bq - 1) with hJ
  set top : ℕ → Prop := fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j with htop
  set Tset := (range (2 ^ q₀)).filter top with hTset
  set p : ℕ → ℕ → ℝ := fun j b => if b = ϖ j then 1 else 0 with hp
  set P : ℕ → ℝ := fun u => ∏ j ∈ Wlow, p j (bit u j) with hP
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  set c0 : ℝ := Real.cos (Real.pi * θ) ^ I.card with hc0
  set E12 : ℝ := MP *
      (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k.factorial) * B +
    MP * ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K).factorial) * B with hE12
  set E3 : ℝ := (2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card with hE3
  have hp0 : ∀ j b, 0 ≤ p j b := fun j b => by rw [hp]; dsimp only; split_ifs <;> norm_num
  have hp1 : ∀ j b, p j b ≤ 1 := fun j b => by rw [hp]; dsimp only; split_ifs <;> norm_num
  have hlow : ∀ u, (∀ j ∈ Wlow, bit u j = ϖ j) → P u = 1 := by
    intro u h
    rw [hP]; dsimp only
    exact prod_eq_one fun j hj => by rw [hp]; dsimp only; rw [if_pos (h j hj)]
  have hlow0 : ∀ u, ¬ (∀ j ∈ Wlow, bit u j = ϖ j) → P u = 0 := by
    intro u h
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    rw [hP]; dsimp only
    exact prod_eq_zero hj (by rw [hp]; dsimp only; rw [if_neg hne])
  have hEP : EVr lam0 P = 1 / 2 ^ Wlow.card := by
    rw [hP, EVr_prod hlam hWlow]
    rw [prod_congr rfl (fun j _ => show (p j 0 + p j 1) / 2 = (1 / 2 : ℝ) by
      rw [hp]; dsimp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hϖ j) with h | h <;> rw [h] <;> norm_num),
      prod_const, one_div_pow]
  have hBq0 : 0 < Bq := by positivity
  have hJmem : ∀ τ, ∀ u ∈ J τ, u / Bq = τ := fun τ u hu => mem_J_div hu
  have hJX : ∀ τ ∈ range (2 ^ q₀), (τ + 1) * Bq - 1 ≤ 2 ^ L := by
    intro τ hτ
    rw [mem_range] at hτ
    have : (τ + 1) * Bq ≤ 2 ^ L := by
      rw [hBq, show 2 ^ L = 2 ^ (L - q₀) * 2 ^ q₀ by rw [← pow_add, Nat.sub_add_cancel hq],
        mul_comm (τ + 1)]
      exact Nat.mul_le_mul_left _ hτ
    omega
  have hJyx : ∀ τ, τ * Bq - 1 ≤ (τ + 1) * Bq - 1 := fun τ => by
    have : τ * Bq ≤ (τ + 1) * Bq := Nat.mul_le_mul_right _ (Nat.le_succ τ)
    omega
  set f : ℕ → ℂ := fun u => (Λ u : ℂ) * ee (θ * Y u) with hf
  set g : ℕ → ℂ := fun u => (Λ u : ℂ) * ((P u : ℂ) * ee (θ * Y u)) with hg
  set ev : ℕ → ℂ := fun u => if u % 2 = 0 then g u else 0 with hev
  have hstep1 : ∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧
      (∀ j ∈ Wlow, bit u j = ϖ j) ∧ (∀ j ∈ Wtop, bit u j = ϖ j)), f u =
      ∑ τ ∈ Tset, ∑ u ∈ J τ, (g u - ev u) := by
    rw [sum_filter, sum_split_J hq, hTset, sum_filter]
    refine sum_congr rfl fun τ hτ => ?_
    by_cases htτ : top τ
    · rw [if_pos htτ]
      refine sum_congr rfl fun u hu => ?_
      have hdiv := hJmem τ u hu
      have htopu : ∀ j ∈ Wtop, bit u j = ϖ j := fun j hj => by
        rw [bit_of_J hdiv (hWtop j hj)]; exact htτ j hj
      rw [hev, hg, hf]; dsimp only
      by_cases hodd : u % 2 = 1
      · rw [if_neg (show ¬ (u % 2 = 0) by omega), sub_zero]
        by_cases hl : ∀ j ∈ Wlow, bit u j = ϖ j
        · rw [if_pos ⟨hodd, hl, htopu⟩, hlow u hl]; push_cast; ring
        · rw [if_neg (fun h => hl h.2.1), hlow0 u hl]; push_cast; ring
      · rw [if_neg (fun h => hodd h.1), if_pos (show u % 2 = 0 by omega), sub_self]
    · rw [if_neg htτ]
      refine sum_eq_zero fun u hu => ?_
      have hdiv := hJmem τ u hu
      rw [if_neg]
      rintro ⟨-, -, htopu⟩
      apply htτ
      intro j hj
      rw [← bit_of_J hdiv (hWtop j hj)]; exact htopu j hj
  have hmom : ∀ τ ∈ Tset, ‖∑ u ∈ J τ, g u -
      (psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) : ℂ) *
        ((EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      E12 + 4 * psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) * EVr lam0 P * E3 := by
    intro τ hτ
    have hτr : τ ∈ range (2 ^ q₀) := (mem_filter.1 hτ).1
    exact D5Rplus.moments_density hlam (hT _ _ (hJyx τ) (hJX τ hτr)) hB hI hWlow hdisj p hp0 hp1
      hMP θ ht K
  have hEvτ : ∀ τ, ‖∑ u ∈ J τ, ev u‖ ≤ ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) := by
    intro τ
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [hev]; dsimp only
    split_ifs
    · rw [hg]; dsimp only
      rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      have hP01 : ‖P u‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (prod_nonneg fun j _ => hp0 j _)]
        exact prod_le_one₀ (fun j _ => hp0 j _) (fun j _ => hp1 j _)
      calc Λ u * ‖P u‖ ≤ Λ u * 1 := mul_le_mul_of_nonneg_left hP01 vonMangoldt_nonneg
        _ = Λ u := mul_one _
    · simp
  have hEvsum : ∑ τ ∈ Tset, ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) ≤ L * Real.log 2 := by
    calc ∑ τ ∈ Tset, ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0)
        ≤ ∑ τ ∈ range (2 ^ q₀), ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun τ _ _ =>
            sum_nonneg fun u _ => by split_ifs; exacts [vonMangoldt_nonneg, le_rfl])
      _ = ∑ u ∈ Ioc 0 (2 ^ L - 1), (if u % 2 = 0 then Λ u else 0) := (sum_split_J hq _).symm
      _ = ∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 0), Λ u := by rw [sum_filter]
      _ ≤ L * Real.log 2 := sum_even_vonMangoldt_le _ (fun u hu => by
          rw [mem_Ioc] at hu; omega)
  rw [hstep1]
  have hcardT : (Tset.card : ℝ) ≤ 2 ^ q₀ := by
    have := card_le_card (filter_subset top (range (2 ^ q₀)))
    rw [card_range] at this
    exact_mod_cast this
  have hMP0 := hMP.nonneg
  have hE12 : 0 ≤ E12 := by positivity
  set ψτ : ℕ → ℝ := fun τ => psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) with hψτ
  have hrw : ∑ τ ∈ Tset, ∑ u ∈ J τ, (g u - ev u) -
      ((1 / 2 ^ Wlow.card * c0 * ∑ τ ∈ Tset, ψτ τ : ℝ) : ℂ) =
      ∑ τ ∈ Tset, (∑ u ∈ J τ, g u - (ψτ τ : ℂ) * (((1 / 2 ^ Wlow.card : ℝ) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)) - ∑ τ ∈ Tset, ∑ u ∈ J τ, ev u := by
    simp_rw [sum_sub_distrib]
    rw [hc0]
    push_cast
    rw [mul_sum]
    ring_nf
  rw [hrw]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ τ ∈ Tset, (∑ u ∈ J τ, g u - (ψτ τ : ℂ) * (((1 / 2 ^ Wlow.card : ℝ) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card))‖ ≤
      ∑ τ ∈ Tset, (E12 + 4 * ψτ τ * (1 / 2 ^ Wlow.card) * E3) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun τ hτ => ?_)
    have := hmom τ hτ
    rw [hEP] at this
    exact this
  have h2 : ‖∑ τ ∈ Tset, ∑ u ∈ J τ, ev u‖ ≤ L * Real.log 2 :=
    (norm_sum_le _ _).trans ((sum_le_sum fun τ _ => hEvτ τ).trans hEvsum)
  have h3 : ∑ τ ∈ Tset, (E12 + 4 * ψτ τ * (1 / 2 ^ Wlow.card) * E3) ≤
      2 ^ q₀ * E12 + 4 * (1 / 2 ^ Wlow.card) * E3 * ∑ τ ∈ Tset, ψτ τ := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    have : ∑ i ∈ Tset, 4 * ψτ i * (1 / 2 ^ Wlow.card) * E3 =
        ∑ i ∈ Tset, 4 * (1 / 2 ^ Wlow.card) * E3 * ψτ i :=
      sum_congr rfl fun i _ => by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hcardT hE12
    linarith
  linarith

/-! ### One pattern -/

open Classical in
/-- **The estimate for one pattern, with free ends** (proof of `thm:e2c-Rplus`, as "One pattern"
of Theorem R): for the class of a good `u₀` (odd, `u₀ ≤ n`, in `𝒞`, `s(u₀) - s(n - u₀)` even),
with `κ = ℓ' - 2j`, the weighted number of `u ≤ n - 1` in the class with `s(u) = s(n - u)` is at
least `M_ϖ 2^{-ℓ'} C(ℓ', j) - (E_S + E_L + M_ϖ e^{-π²η²ℓ'})`. Changes from `pattern_estimate`:
the class has norm `(L+2)^{|W_mid|+2}` (large frequencies), the pattern at `W_low` norm
`(L+2)^{|W_mid|+1}` (small frequencies), and the moment remainder carries `2^{-|W_low|}`
(Lemma `lem:e2c-moments`). Hypotheses: `2A ≤ L`, `A ≤ μ`. -/
theorem pattern_estimate_plus {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    {n A T μ q₀ : ℕ} (hn3 : 3 ≤ n) (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ)
    (hμT : μ + T ≤ n.size) (hAL : 2 * A ≤ n.size) (hAμ : A ≤ μ)
    (hsplit : ∀ j < n.size, InWplus n n.size A T j → j < n.size - μ ∨ n.size - q₀ ≤ j)
    {B : ℝ} (hB : 0 ≤ B)
    (hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ n.size → ∀ (F : ℕ → ℂ) (M : ℝ),
      HasExp (2 ^ (n.size - μ)) F M →
        ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (n.size - μ) F‖ ≤ M * B)
    {u₀ : ℕ} (hu₀n : u₀ ≤ n) (hodd : u₀ % 2 = 1) (hC : InCplus n n.size A T u₀)
    (heven : Even (Dfun n u₀))
    {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t) (K : ℕ)
    (hbig : (Wset n n.size A T).card + 2 * μ ≤ (Iset n n.size A T μ (n.size - μ)).card) :
    ∃ j, j ≤ (Iset n n.size A T μ (n.size - μ)).card ∧
      ((Iset n n.size A T μ (n.size - μ)).card ≤ 2 * j + 2 * ((Wset n n.size A T).card + 2 * μ)) ∧
      (2 * j ≤ (Iset n n.size A T μ (n.size - μ)).card + 2 * ((Wset n n.size A T).card + 2 * μ)) ∧
      (1 / 2 ^ (Wlow n n.size A T (n.size - μ)).card *
          ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size A T q₀,
            bit τ (j - (n.size - q₀)) = bit u₀ j),
          psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1)) *
        ((Iset n n.size A T μ (n.size - μ)).card.choose j /
          2 ^ (Iset n n.size A T μ (n.size - μ)).card) -
      ((4 * η + 2 / ((2 ^ n.size : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) *
          ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n n.size A T u = key n n.size A T u₀), Λ u +
          n.size +
          (2 ^ q₀ * (((n.size : ℝ) + 2) ^ ((Wmid n n.size A T).card + 1) *
              (∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) *
                ((Iset n n.size A T μ (n.size - μ)).card *
                ((n.size - μ : ℕ) + 2))) ^ k / k.factorial) * B +
            ((n.size : ℝ) + 2) ^ ((Wmid n n.size A T).card + 1) *
              ((2 * Real.pi * (2 * η) * ((Iset n n.size A T μ (n.size - μ)).card *
                ((n.size - μ : ℕ) + 2))) ^ (2 * K) / (2 * K).factorial) * B) +
            4 * (1 / 2 ^ (Wlow n n.size A T (n.size - μ)).card) *
              ((2 * Real.pi * (2 * η) / t) ^ (2 * K) *
              Real.cosh (t / 2) ^ (Iset n n.size A T μ (n.size - μ)).card) *
              ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size A T q₀,
                bit τ (j - (n.size - q₀)) = bit u₀ j),
                psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1) +
            n.size * Real.log 2)) +
        (((n.size : ℝ) + 2) ^ ((Wmid n n.size A T).card + 2) *
          (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - 4 * c₁ * η ^ 2))) +
        (1 / 2 ^ (Wlow n n.size A T (n.size - μ)).card *
          ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size A T q₀,
            bit τ (j - (n.size - q₀)) = bit u₀ j),
          psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1)) *
          Real.exp (-(Real.pi ^ 2 * η ^ 2 * (Iset n n.size A T μ (n.size - μ)).card))) ≤
      ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n n.size A T u = key n n.size A T u₀),
        if Dfun n u = 0 then Λ u else 0 := by
  set L := n.size with hLdef
  set lam0 := L - μ with hlam0
  set W := Wset n L A T with hW
  set I := Iset n L A T μ lam0 with hI
  set O := Oset n L A T μ lam0 with hO
  set ℓ := I.card with hℓ
  set S := (Icc 1 (n - 1)).filter (fun u => key n L A T u = key n L A T u₀) with hS
  set Tset := (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n L A T q₀,
    bit τ (j - (L - q₀)) = bit u₀ j) with hTset
  set Mv : ℝ := 1 / 2 ^ (Wlow n L A T lam0).card *
    ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) with hMv
  set MP : ℝ := ((L : ℝ) + 2) ^ ((Wmid n L A T).card + 1) with hMPdef
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hu₀X : u₀ < 2 ^ L := lt_of_le_of_lt hu₀n hnX
  have hL1 : 1 ≤ L := by omega
  have hlamL : lam0 + μ = L := by omega
  have hlam1 : 1 ≤ lam0 := by omega
  obtain ⟨hcover, hWI, hWO, hIO⟩ := partition_WIO (n := n) (L := L) (A := A) (T := T) (μ := μ)
    (lam0 := lam0) (by omega)
  set c₀ : ℤ := Aw n L A T u₀ - 2 * ∑ j ∈ W, (bit u₀ j : ℤ) - (L - W.card : ℤ) with hc₀
  set κ : ℤ := c₀ + 2 * ∑ j ∈ W, (bit u₀ j : ℤ) + ℓ with hκ
  have hcls : ∀ u, u < 2 ^ L → key n L A T u = key n L A T u₀ →
      u ≤ n ∧ Dfun n u = c₀ + 2 * s u := by
    intro u hu hk
    obtain ⟨-, hun, hD⟩ := class_facts hnX hu hu₀X hu₀n hC hk
    exact ⟨hun, by rw [Dfun, hD]⟩
  have hcard : W.card + ℓ + O.card = L := by
    have h1 : (W ∪ I ∪ O).card = W.card + I.card + O.card := by
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hWO, hIO⟩),
        card_union_of_disjoint hWI]
    rw [hcover, card_range] at h1
    rw [hℓ]; omega
  have hκval : κ = Aw n L A T u₀ - O.card := by
    rw [hκ, hc₀]
    have : (W.card : ℤ) + ℓ + O.card = L := by exact_mod_cast hcard
    linarith
  have hOcard : O.card ≤ 2 * μ := card_Oset_le hlamL
  have hκabs : |κ| ≤ W.card + 2 * μ := by
    rw [hκval]
    have hA : |Aw n L A T u₀| ≤ W.card := abs_Aw_le n L A T u₀
    have : ((O.card : ℕ) : ℤ) ≤ 2 * μ := by exact_mod_cast hOcard
    rw [abs_le] at hA ⊢
    constructor <;> push_cast at hA ⊢ <;> linarith [hA.1, hA.2]
  have hc₀even : Even c₀ := by
    have h := (hcls u₀ hu₀X rfl).2
    rw [h] at heven
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - s u₀, by linarith⟩
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, κ = ℓ - 2 * j := by
    obtain ⟨m, hm⟩ := hc₀even
    refine ⟨((ℓ - κ) / 2).toNat, ?_⟩
    have hdiv : (ℓ - κ) % 2 = 0 := by rw [hκ, hm]; omega
    have hbigZ : ((W.card : ℕ) : ℤ) + 2 * μ ≤ ℓ := by exact_mod_cast hbig
    have hnn : 0 ≤ (ℓ - κ) / 2 := by
      have := (abs_le.1 hκabs).2; omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  have hjℓ : j ≤ ℓ := by
    have := (abs_le.1 hκabs).1
    omega
  refine ⟨j, hjℓ, ?_, ?_, ?_⟩
  · have := (abs_le.1 hκabs).2; omega
  · have := (abs_le.1 hκabs).1; omega
  have hIsub : I ⊆ Ico 1 lam0 := Iset_sub hμ1
  have hℓL : ℓ < 2 ^ L := by
    have h1 : ℓ ≤ lam0 := by
      have := card_le_card hIsub
      rw [Nat.card_Ico] at this
      rw [hℓ]; omega
    exact lt_of_le_of_lt (h1.trans (by omega)) (Nat.lt_two_pow_self)
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  set σ : ℕ → ℝ := fun u => ∑ j ∈ O, (bit u j : ℝ) with hσ
  have hmemS : ∀ u ∈ S, u < 2 ^ L ∧ 1 ≤ u ∧ key n L A T u = key n L A T u₀ := by
    intro u hu
    rw [hS, mem_filter, mem_Icc] at hu
    exact ⟨by omega, hu.1.1, hu.2⟩
  have hDS : ∀ u ∈ S, Even (Dfun n u) ∧ |Dfun n u| < 2 * 2 ^ L := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨hun, hD⟩ := hcls u huX hk
    refine ⟨?_, ?_⟩
    · rw [hD]; obtain ⟨m, hm⟩ := hc₀even; exact ⟨m + s u, by rw [hm]; ring⟩
    · have h1 := s_le_of_lt_two_pow huX
      have h2 := s_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le n u) hnX)
      have h3 : (L : ℤ) < 2 * 2 ^ L := by
        have := Nat.lt_two_pow_self (n := L); push_cast
        exact_mod_cast (by omega : L < 2 * 2 ^ L)
      rw [Dfun, abs_lt]; constructor <;> push_cast <;> omega
  have hDdec : ∀ u ∈ S, (Dfun n u : ℝ) = (κ : ℝ) + 2 * Y u + 2 * σ u := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨-, hD⟩ := hcls u huX hk
    have h := D_decomp huX hcover hWI hWO hIO hD
    have hW' : ∑ j ∈ W, (bit u j : ℝ) = ∑ j ∈ W, (bit u₀ j : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [key_eq_iff.1 hk j hj]
    rw [h, hW', hκ]
    push_cast
    ring
  have hMv0 : 0 ≤ Mv := by
    rw [hMv]; exact mul_nonneg (by positivity) (sum_nonneg fun τ _ => psiJ_nonneg _ _)
  have hψS0 : 0 ≤ ∑ u ∈ S, Λ u := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hψT0 : 0 ≤ ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) :=
    sum_nonneg fun _ _ => psiJ_nonneg _ _
  apply pattern_count'' (M := 2 ^ L) hℓL hjℓ S (fun u => Λ u) (Dfun n) hDS hMv0 hη hη1
  · positivity
  · have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  · -- small frequencies
    intro α hα
    set S' := (Ioc 0 (2 ^ L - 1)).filter (fun u => key n L A T u = key n L A T u₀) with hS'
    have hSS : S ⊆ S' := by
      intro u hu
      obtain ⟨huX, hu1, hk⟩ := hmemS u hu
      rw [hS', mem_filter, mem_Ioc]
      exact ⟨⟨hu1, by omega⟩, hk⟩
    have hrest : ∑ u ∈ S' \ S, Λ u ≤ L := by
      have hsub : S' \ S ⊆ {n} := by
        intro u hu
        rw [mem_sdiff, hS', mem_filter, mem_Ioc] at hu
        obtain ⟨⟨⟨hu1, huX⟩, hk⟩, hnS⟩ := hu
        have hun := (hcls u (by omega) hk).1
        rw [mem_singleton]
        by_contra hne
        exact hnS (by rw [hS, mem_filter, mem_Icc]; exact ⟨⟨hu1, by omega⟩, hk⟩)
      calc ∑ u ∈ S' \ S, Λ u ≤ ∑ u ∈ ({n} : Finset ℕ), Λ u :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
        _ = Λ n := sum_singleton _ _
        _ ≤ Real.log n := vonMangoldt_le_log
        _ ≤ L := by
            have h1 : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hnX.le
            have h2 := Real.log_le_log (by positivity) h1
            rw [Real.log_pow] at h2
            have := Real.log_two_lt_d9
            nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hfilt : (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧
        (∀ j ∈ Wlow n L A T lam0, bit u j = bit u₀ j) ∧
        (∀ j ∈ Wtop n L A T q₀, bit u j = bit u₀ j)) = S' := by
      rw [hS']
      exact filter_congr fun u _ => (key_iff_parts hL1 hT hodd hsplit).symm
    have hMP := hasExp_Plow (n := n) (L := L) (A := A) (T := T) (lam0 := lam0) (by omega)
      (by omega) (bit u₀) (bit_le_one u₀) u₀ (fun _ => rfl)
    have hsfc := small_freq_class_density (L := L) (q₀ := q₀) (lam0 := lam0)
      (Wlow := Wlow n L A T lam0) (Wtop := Wtop n L A T q₀) (I := I) (by omega) hlam1 hB hTr
      Wlow_sub hIsub disjoint_Wlow_Iset (fun j hj => by
        simp only [Wtop, mem_filter] at hj; exact hj.2) (bit u₀) (bit_le_one u₀) hMP
      (2 * α) ht K
    rw [hfilt] at hsfc
    have hσb : ∀ u ∈ S, 0 ≤ σ u ∧ σ u ≤ O.card := by
      intro u _
      refine ⟨sum_nonneg fun j _ => Nat.cast_nonneg _, ?_⟩
      calc σ u ≤ ∑ j ∈ O, (1 : ℝ) := sum_le_sum fun j _ => by exact_mod_cast bit_le_one u j
        _ = O.card := by simp
    have hglue := small_glue hSS (fun u => Λ u) (fun _ => vonMangoldt_nonneg) (κ := (κ : ℝ))
      (m := (O.card : ℝ)) (Y := Y) (σ := σ) (D := Dfun n) hDdec hσb α hsfc hrest
    have hz : ee (α * (κ : ℝ)) * (((1 / 2 ^ (Wlow n L A T lam0).card *
        Real.cos (Real.pi * (2 * α)) ^ ℓ *
        ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) : ℝ)) : ℂ) =
        (Mv : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ) := by
      rw [show (κ : ℝ) = (ℓ : ℝ) - 2 * j by rw [hjdef]; push_cast; ring,
        show Real.pi * (2 * α) = 2 * Real.pi * α by ring, hMv]
      push_cast
      ring
    rw [hz] at hglue
    refine hglue.trans ?_
    have hα0 : |α| ≤ η := hα
    have h2α : |2 * α| ≤ 2 * η := by rw [abs_mul, abs_two]; linarith
    have hOR : (O.card : ℝ) ≤ 2 * μ := by exact_mod_cast hOcard
    rw [hℓ]
    have hA1 : (0 : ℝ) ≤ MP := by positivity
    have hcI : (0 : ℝ) ≤ (I.card : ℝ) * ((lam0 : ℝ) + 2) := by positivity
    have hb0 : 0 ≤ 2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) := by positivity
    have hb : 2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) ≤
        2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) := by
      apply mul_le_mul_of_nonneg_right _ hcI
      exact mul_le_mul_of_nonneg_left h2α (by positivity)
    have hsumk : ∑ k ∈ range (2 * K), (2 * Real.pi * |2 * α| *
        ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ k / (k.factorial : ℝ) ≤ ∑ k ∈ range (2 * K),
          (2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ k / (k.factorial : ℝ) :=
      sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb k)
        (Nat.cast_nonneg _)
    have hpowK : (2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ (2 * K) /
        ((2 * K).factorial : ℝ) ≤
        (2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ (2 * K) /
          ((2 * K).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb _) (Nat.cast_nonneg _)
    have ht1 : (2 * Real.pi * |2 * α| / t) ^ (2 * K) ≤ (2 * Real.pi * (2 * η) / t) ^ (2 * K) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2α (by positivity)) ht.le
    have hcosh : 0 ≤ Real.cosh (t / 2) ^ I.card := by positivity
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumk hA1) hB
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowK hA1) hB
    have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht1 hcosh)
        (by positivity : (0 : ℝ) ≤ 4 * (1 / 2 ^ (Wlow n L A T lam0).card))) hψT0
    have e4 : 4 * Real.pi * |α| * (O.card : ℝ) * ∑ u ∈ S, Λ u ≤
        4 * Real.pi * η * (2 * μ) * ∑ u ∈ S, Λ u := by
      apply mul_le_mul_of_nonneg_right _ hψS0
      exact mul_le_mul (mul_le_mul_of_nonneg_left hα0 (by positivity)) hOR (Nat.cast_nonneg _)
        (by positivity)
    have hq : (0 : ℝ) ≤ 2 ^ q₀ := by positivity
    have e5 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hq
    linarith
  · -- large frequencies
    intro α hα1 hα2
    have hF := hasExp_class (n := n) (L := L) (A := A) (T := T) hAL u₀
    have hLF := large_freq_class hP1 hK₁ hc₁ hF (D := Dfun n) (c := c₀) (x := n - 1)
      (fun u hu hFu => (hcls u (by rw [mem_Icc] at hu; omega)
        (by by_contra h; exact hFu (if_neg h))).2) hη
      (dnorm_ge_of_mem (by linarith) (by linarith)) (by omega)
    have hsum : ∑ u ∈ S, (((fun u => Λ u) u : ℝ) : ℂ) * ee (α * Dfun n u) =
        ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) *
          (if key n L A T u = key n L A T u₀ then (1 : ℂ) else 0) * ee (α * Dfun n u) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hsum]
    exact hLF

/-! ### Summing over the patterns, with the density -/

open Classical in
/-- `|W| = 1 + |W_low| + |W_top|` when every position of `W` is `0`, low, or at the top. -/
theorem card_W_split {n L A T μ q₀ : ℕ} (hL1 : 1 ≤ L) (hT1 : 1 ≤ T) (hμL : μ < L) (hq : q₀ ≤ μ)
    (hsplit : ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j) :
    (Wset n L A T).card = 1 + (Wlow n L A T (L - μ)).card + (Wtop n L A T q₀).card := by
  have h0 : 0 ∈ Wset n L A T := zero_mem_Wset hL1 hT1
  have hone : ∀ j ∈ Wset n L A T, 1 = (if j = 0 then 1 else 0) +
      (if 1 ≤ j ∧ j < L - μ then 1 else 0) + (if L - q₀ ≤ j then 1 else 0) := by
    intro j hj
    have hW := (mem_filter.1 hj).2
    have hjL := mem_range.1 (mem_filter.1 hj).1
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega)]
      rcases hsplit j hjL hW with h | h
      · rw [if_pos ⟨hjpos, h⟩, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos h]
  rw [card_eq_sum_ones, sum_congr rfl hone, sum_add_distrib, sum_add_distrib, Wlow, Wtop,
    card_filter, card_filter, sum_ite_eq' (Wset n L A T) 0 (fun _ => (1 : ℕ)), if_pos h0]

open Classical in
/-- A class has `2^{L - |W|}` members below `2^L`. -/
theorem card_class (n L A T u₀ : ℕ) :
    ((range (2 ^ L)).filter (fun u => key n L A T u = key n L A T u₀)).card =
      2 ^ (L - (Wset n L A T).card) := by
  have hsub : Wset n L A T ⊆ range L := fun j hj => (mem_filter.1 hj).1
  rw [← card_prescribed hsub (bit u₀) (bit_le_one u₀)]
  congr 1
  exact filter_congr fun u _ => key_eq_iff

open Classical in
/-- **The good `u` are the union of their classes**: `#G = #V · 2^{L - |W|}`. -/
theorem card_good_eq {n A T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
        InCplus n n.size A T u)).card =
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
        InCplus n n.size A T u)).image (key n n.size A T)).card *
        2 ^ (n.size - (Wset n n.size A T).card) := by
  set L := n.size
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
    InCplus n L A T u) with hG
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hL1 : 1 ≤ L := Nat.size_pos.2 hn
  have hmaps : ∀ u ∈ G, key n L A T u ∈ G.image (key n L A T) := fun u hu => mem_image_of_mem _ hu
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_const_nat
  intro v hv
  obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hv
  rw [hG, mem_filter, mem_range] at hu₀
  obtain ⟨hu₀n, hodd, heven, hC⟩ := hu₀
  rw [← card_class n L A T u₀]
  congr 1
  ext u
  simp only [mem_filter, mem_range, hG]
  constructor
  · rintro ⟨⟨hun, -⟩, hk⟩; exact ⟨by omega, hk⟩
  · rintro ⟨huX, hk⟩
    obtain ⟨hCu, hun, hD⟩ := class_facts hnX huX (by omega) (by omega) hC hk
    refine ⟨⟨by omega, odd_of_key hL1 hT hodd hk, ?_, hCu⟩, hk⟩
    obtain ⟨-, -, hD₀⟩ := class_facts hnX (by omega : u₀ < 2 ^ L) (by omega) (by omega) hC rfl
    rw [Dfun] at heven ⊢
    rw [hD₀] at heven
    rw [hD]
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - s u₀ + s u, by linarith⟩

open Classical in
/-- At most `2^{|W_low|}` patterns of odd `u` agree with a given `τ` at `W_top`: a pattern is
determined by its digit at `0` (which is `1`), at `W_low`, and at `W_top`. -/
theorem card_compatible_le {n L A T μ q₀ : ℕ} (hL1 : 1 ≤ L) (hT1 : 1 ≤ T)
    (hsplit : ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j) (G : Finset ℕ)
    (hG : ∀ u ∈ G, u % 2 = 1) (τ : ℕ) :
    ((G.image (key n L A T)).filter (fun v => ∀ j ∈ Wtop n L A T q₀,
        bit τ (j - (L - q₀)) = v j)).card ≤ 2 ^ (Wlow n L A T (L - μ)).card := by
  set Vτ := (G.image (key n L A T)).filter (fun v => ∀ j ∈ Wtop n L A T q₀,
    bit τ (j - (L - q₀)) = v j) with hVτ
  set Wl := Wlow n L A T (L - μ) with hWl
  have hinj : Set.InjOn (fun v : ℕ → ℕ => Wl.filter (fun j => v j = 1)) Vτ := by
    intro v hv v' hv' heq
    simp only [hVτ, coe_filter, Set.mem_setOf_eq, mem_image] at hv hv'
    obtain ⟨⟨u, hu, rfl⟩, htop⟩ := hv
    obtain ⟨⟨u', hu', rfl⟩, htop'⟩ := hv'
    simp only at heq
    funext j
    by_cases hjW : j ∈ Wset n L A T
    · have hjL := mem_range.1 (mem_filter.1 hjW).1
      have hWj := (mem_filter.1 hjW).2
      simp only [key, if_pos hjW]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [bit_zero_eq_mod, bit_zero_eq_mod, hG u hu, hG u' hu']
      · rcases hsplit j hjL hWj with hlo | hhi
        · have hjl : j ∈ Wl := mem_filter.2 ⟨hjW, hjpos, hlo⟩
          have h1 : j ∈ Wl.filter (fun j => key n L A T u j = 1) ↔
              j ∈ Wl.filter (fun j => key n L A T u' j = 1) := by rw [heq]
          rw [mem_filter, mem_filter] at h1
          have hk1 : key n L A T u j = bit u j := if_pos hjW
          have hk2 : key n L A T u' j = bit u' j := if_pos hjW
          rw [hk1, hk2] at h1
          have hb := bit_le_one u j
          have hb' := bit_le_one u' j
          have := h1
          by_cases hb1 : bit u j = 1
          · have : bit u' j = 1 := (this.1 ⟨hjl, hb1⟩).2
            omega
          · have : ¬ bit u' j = 1 := fun h => hb1 (this.2 ⟨hjl, h⟩).2
            omega
        · have hjt : j ∈ Wtop n L A T q₀ := mem_filter.2 ⟨hjW, hhi⟩
          have e1 := htop j hjt
          have e2 := htop' j hjt
          simp only [key, if_pos hjW] at e1 e2
          rw [← e1, ← e2]
    · simp only [key, if_neg hjW]
  calc Vτ.card = (Vτ.image (fun v : ℕ → ℕ => Wl.filter (fun j => v j = 1))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ Wl.powerset.card := card_le_card (fun S hS => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hS
        exact mem_powerset.2 (filter_subset _ _))
    _ = 2 ^ Wl.card := card_powerset _

open Classical in
/-- **Summing over the patterns with the density** (proof of `thm:e2c-Rplus`, "Summing over the
patterns": `Σ_ϖ M_ϖ ≤ ψ(X)`): with `M_v = 2^{-|W_low|} Σ_{τ ∼ v} ψ(J_τ)`,
`Σ_{v ∈ V} M_v ≤ Σ_{τ < 2^{q₀}} ψ(J_τ) ≤ 6 · 2^L`. -/
theorem sum_Mv_le {n L A T μ q₀ : ℕ} (hL1 : 1 ≤ L) (hT1 : 1 ≤ T) (hq : q₀ ≤ L)
    (hsplit : ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j) (G : Finset ℕ)
    (hG : ∀ u ∈ G, u % 2 = 1) :
    ∑ v ∈ G.image (key n L A T), 1 / 2 ^ (Wlow n L A T (L - μ)).card *
        ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n L A T q₀,
          bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) ≤ 6 * 2 ^ L := by
  set V := G.image (key n L A T)
  set w := (Wlow n L A T (L - μ)).card
  set ψτ : ℕ → ℝ := fun τ => psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)
  have hswap : ∑ v ∈ V, ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n L A T q₀,
        bit τ (j - (L - q₀)) = v j), ψτ τ =
      ∑ τ ∈ range (2 ^ q₀), ψτ τ * (V.filter (fun v => ∀ j ∈ Wtop n L A T q₀,
        bit τ (j - (L - q₀)) = v j)).card := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hbound : ∀ τ ∈ range (2 ^ q₀), ψτ τ * (V.filter (fun v => ∀ j ∈ Wtop n L A T q₀,
        bit τ (j - (L - q₀)) = v j)).card ≤ ψτ τ * 2 ^ w := by
    intro τ _
    apply mul_le_mul_of_nonneg_left _ (psiJ_nonneg _ _)
    exact_mod_cast card_compatible_le (μ := μ) hL1 hT1 hsplit G hG τ
  have hw : (0 : ℝ) < 2 ^ w := by positivity
  rw [← mul_sum, hswap]
  calc 1 / 2 ^ w * ∑ τ ∈ range (2 ^ q₀), ψτ τ * (V.filter (fun v => ∀ j ∈ Wtop n L A T q₀,
        bit τ (j - (L - q₀)) = v j)).card
      ≤ 1 / 2 ^ w * ∑ τ ∈ range (2 ^ q₀), ψτ τ * 2 ^ w :=
        mul_le_mul_of_nonneg_left (sum_le_sum hbound) (by positivity)
    _ = ∑ τ ∈ range (2 ^ q₀), ψτ τ := by
        rw [← sum_mul]; field_simp
    _ ≤ 6 * 2 ^ L := sum_psiJ_all_le hq

open Classical in
/-- The classes are disjoint: the sum over the patterns of the class sums is at most the whole sum
(for non-negative terms). -/
theorem sum_classes_le {n L A T : ℕ} (V : Finset (ℕ → ℕ)) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ v ∈ V, ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v), f u ≤
      ∑ u ∈ Icc 1 (n - 1), f u := by
  have hmaps : ∀ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u ∈ V), key n L A T u ∈ V :=
    fun u hu => (mem_filter.1 hu).2
  have h := sum_fiberwise_of_maps_to hmaps f
  have hfib : ∀ v ∈ V, ((Icc 1 (n - 1)).filter (fun u => key n L A T u ∈ V)).filter
      (fun u => key n L A T u = v) = (Icc 1 (n - 1)).filter (fun u => key n L A T u = v) := by
    intro v hv
    rw [filter_filter]
    congr 1; ext u
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ hv, h⟩
  rw [sum_congr rfl fun v hv => by rw [hfib v hv]] at h
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => hf u)

/-- Aggregation of per-pattern lower bounds `p M_v - q S_v - r M_v - k ≤ c_v`. -/
theorem aggregate2 {α : Type*} (V : Finset α) (M S c : α → ℝ) {p q r k : ℝ}
    (h : ∀ v ∈ V, p * M v - q * S v - r * M v - k ≤ c v) :
    p * ∑ v ∈ V, M v - q * ∑ v ∈ V, S v - r * ∑ v ∈ V, M v - V.card * k ≤ ∑ v ∈ V, c v := by
  have h' := sum_le_sum h
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h'
  linarith

/-! ### The bound for one `n` -/

/-- The error `2^{q₀} E_{12}` of the small frequencies (at `|θ| = 2η`), with the norm
`(L+2)^{|W_mid|+1}` of the pattern at `W_low`. -/
noncomputable def E12p (L lam0 wm ℓ q₀ K : ℕ) (η B : ℝ) : ℝ :=
  2 ^ q₀ * (((L : ℝ) + 2) ^ (wm + 1) *
      (∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ k / k.factorial) * B +
    ((L : ℝ) + 2) ^ (wm + 1) *
      ((2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ (2 * K) / (2 * K).factorial) * B)

/-- The large-frequency error of one pattern, with the norm `(L+2)^{|W_mid|+2}` of a class. -/
noncomputable def ELp (L wm n : ℕ) (c₁ K₁ η : ℝ) : ℝ := ((L : ℝ) + 2) ^ (wm + 2) *
  (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - 4 * c₁ * η ^ 2))

open Classical in
/-- **Theorem R⁺ for one `n`** (the bound before the asymptotics): with `G` the good `u`, `V`
their patterns, `ℓ = |I′|`, `s₀ = |W| + 2μ` and `c_m = (1 - 2s₀(s₀+1)/ℓ)/√(2ℓ+2) ≥ 0`, the
weighted number of `u ≤ n - 1` with `s(u) = s(n - u)` is at least
`c_m (2|G| - |V|(1 + 2^{q₀}E_J)) - (4η + 2/X)(4πη·2μ·6X + |V|(L + E₁₂ + L log 2) + 4E₃·6X)
  - |V| E_L - e^{-π²η²ℓ}·6X`, `X = 2^L`. Unlike Theorem R (`bound_fixed_n`), the moment
remainder `E₃` and the model tail `e^{-π²η²ℓ}` enter with `6X = ` a bound for `Σ_v M_v` and not
`|V| · 6X` (the density, `sum_Mv_le`). -/
theorem bound_fixed_n_plus {c₁ K₁ c₃ c₄ C : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄)
    {n A T μ q₀ : ℕ} (hn3 : 3 ≤ n) (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ)
    (hμT : μ + T ≤ n.size) (hAL : 2 * A ≤ n.size) (hAμ : A ≤ μ)
    (hsplit : ∀ j < n.size, InWplus n n.size A T j → j < n.size - μ ∨ n.size - q₀ ≤ j)
    (hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (n.size * Real.log 2 / 2)))
    {B : ℝ} (hB : 0 ≤ B)
    (hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ n.size → ∀ (F : ℕ → ℂ) (M : ℝ),
      HasExp (2 ^ (n.size - μ)) F M →
        ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (n.size - μ) F‖ ≤ M * B)
    {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t) (K : ℕ)
    (hbig : (Wset n n.size A T).card + 2 * μ ≤ (Iset n n.size A T μ (n.size - μ)).card)
    (hcm : 0 ≤ (1 - 2 * (((Wset n n.size A T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size A T).card + 2 * μ : ℕ) + 1) / (Iset n n.size A T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n n.size A T μ (n.size - μ)).card + 2)) :
    (1 - 2 * (((Wset n n.size A T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size A T).card + 2 * μ : ℕ) + 1) / (Iset n n.size A T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n n.size A T μ (n.size - μ)).card + 2) *
      (2 * ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InCplus n n.size A T u)).card -
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InCplus n n.size A T u)).image (key n n.size A T)).card *
          (1 + 2 ^ q₀ * EJq n.size C c₄)) -
      (4 * η + 2 / ((2 ^ n.size : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ n.size) +
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InCplus n n.size A T u)).image (key n n.size A T)).card *
          (n.size + E12p n.size (n.size - μ) (Wmid n n.size A T).card
            (Iset n n.size A T μ (n.size - μ)).card q₀ K η B + n.size * Real.log 2) +
        4 * E3q (Iset n n.size A T μ (n.size - μ)).card K η t * (6 * 2 ^ n.size)) -
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InCplus n n.size A T u)).image (key n n.size A T)).card *
        ELp n.size (Wmid n n.size A T).card n c₁ K₁ η -
      Real.exp (-(Real.pi ^ 2 * η ^ 2 * (Iset n n.size A T μ (n.size - μ)).card)) *
        (6 * 2 ^ n.size) ≤
      ∑ u ∈ Icc 1 (n - 1), if Dfun n u = 0 then Λ u else 0 := by
  set L := n.size with hLdef
  set lam0 := L - μ with hlam0
  set W := Wset n L A T with hW
  set I := Iset n L A T μ lam0 with hI
  set ℓ := I.card with hℓ
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
    InCplus n L A T u) with hG
  set V := G.image (key n L A T) with hV
  set s₀ : ℕ := W.card + 2 * μ with hs₀
  set cm : ℝ := (1 - 2 * (s₀ : ℝ) * ((s₀ : ℝ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) with hcmdef
  set eη := Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) with heη
  set w := (Wlow n L A T lam0).card with hw
  set a : ℝ := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) with ha
  set b : ℝ := 4 * Real.pi * η * (2 * μ) with hb
  set E12 := E12p L lam0 (Wmid n L A T).card ℓ q₀ K η B with hE12
  set E3 := E3q ℓ K η t with hE3
  set EL := ELp L (Wmid n L A T).card n c₁ K₁ η with hEL
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hq : q₀ ≤ L := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hL1 : 1 ≤ L := by omega
  have hEJ0 : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hWtopW : ∀ j ∈ Wtop n L A T q₀, j ∈ W := fun j hj => (mem_filter.1 hj).1
  have hWt : ∀ j ∈ Wtop n L A T q₀, L - q₀ ≤ j ∧ j < L := fun j hj =>
    ⟨(mem_filter.1 hj).2, mem_range.1 (mem_filter.1 (mem_filter.1 hj).1).1⟩
  -- the per-pattern bound, in the form of `pattern_estimate_plus`
  have hLB : ∀ v ∈ V,
      cm * (1 / 2 ^ w * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
          ∀ j ∈ Wtop n L A T q₀, bit τ (j - (L - q₀)) = v j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)) -
        (a * b) * (∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v), Λ u) -
        (a * 4 * E3 + eη) * (1 / 2 ^ w * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
          ∀ j ∈ Wtop n L A T q₀, bit τ (j - (L - q₀)) = v j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)) -
        (a * L + a * E12 + a * (L * Real.log 2) + EL) ≤
      ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v),
        if Dfun n u = 0 then Λ u else 0 := by
    intro v hv
    obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hv
    rw [hG, mem_filter, mem_range] at hu₀
    obtain ⟨hu₀n, hodd, heven, hC⟩ := hu₀
    obtain ⟨j, hjℓ, h1, h2, hest⟩ := pattern_estimate_plus hP1 hK₁ hc₁ hn3 hT hμ1 hq0 hμT hAL
      hAμ hsplit hB hTr (by omega) hodd hC heven hη hη1 ht K hbig
    have hkey : ∀ i ∈ Wtop n L A T q₀, key n L A T u₀ i = bit u₀ i := fun i hi => by
      unfold key
      exact if_pos (hWtopW i hi)
    have hTs : (range (2 ^ q₀)).filter (fun τ => ∀ i ∈ Wtop n L A T q₀,
        bit τ (i - (L - q₀)) = key n L A T u₀ i) = (range (2 ^ q₀)).filter (fun τ =>
          ∀ i ∈ Wtop n L A T q₀, bit τ (i - (L - q₀)) = bit u₀ i) :=
      filter_congr fun τ _ => forall₂_congr fun i hi => by rw [hkey i hi]
    rw [hTs]
    set Sψ := ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ i ∈ Wtop n L A T q₀, bit τ (i - (L - q₀)) = bit u₀ i),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) with hSψ
    set SΛ := ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = key n L A T u₀), Λ u
      with hSΛ
    have hml := model_lower (ℓ := ℓ) (j := j) (s := s₀) hℓ1 hjℓ h2 h1
    have hMv0 : 0 ≤ 1 / 2 ^ w * Sψ :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => psiJ_nonneg _ _)
    have hMC := mul_le_mul_of_nonneg_left hml hMv0
    have hE12e : E12 = 2 ^ q₀ * (((L : ℝ) + 2) ^ ((Wmid n L A T).card + 1) *
        (∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ k /
          k.factorial) * B +
        ((L : ℝ) + 2) ^ ((Wmid n L A T).card + 1) *
          ((2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ (2 * K) / (2 * K).factorial) * B) :=
      rfl
    have hE3e : E3 = (2 * Real.pi * (2 * η) / t) ^ (2 * K) * Real.cosh (t / 2) ^ ℓ := rfl
    have hELe : EL = ((L : ℝ) + 2) ^ ((Wmid n L A T).card + 2) *
        (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - 4 * c₁ * η ^ 2)) := rfl
    rw [← hE12e, ← hE3e, ← hELe] at hest
    push_cast at hMC
    have eq1 : 4 * (1 / 2 ^ w) * E3 * Sψ = 4 * E3 * (1 / 2 ^ w * Sψ) := by ring
    rw [eq1] at hest
    have eq2 : cm * (1 / 2 ^ w * Sψ) = (1 / 2 ^ w * Sψ) * cm := by ring
    simp only [← hLdef] at hest
    simp only [← hlam0, ← hI, ← hℓ, ← hw, ← ha, ← hb, ← heη] at hest
    rw [← hcmdef] at hMC
    linarith [hest, hMC, eq2]
  have hagg := aggregate2 V
    (fun v => 1 / 2 ^ w * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
          ∀ j ∈ Wtop n L A T q₀, bit τ (j - (L - q₀)) = v j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1))
    (fun v => ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v), Λ u)
    (fun v => ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v),
        if Dfun n u = 0 then Λ u else 0) hLB
  -- the sums of `M_v`
  have hsplit' : ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j := hsplit
  have hWc : W.card = 1 + w + (Wtop n L A T q₀).card :=
    card_W_split (n := n) (L := L) (A := A) (T := T) (μ := μ) (q₀ := q₀) hL1 hT (by omega) hq0
      hsplit'
  have hMlow : ∀ v ∈ V, 2 * (2 : ℝ) ^ (L - W.card) - (1 + 2 ^ q₀ * EJq L C c₄) ≤
      1 / 2 ^ w * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L A T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) := by
    intro v hv
    obtain ⟨u₀, -, rfl⟩ := mem_image.1 hv
    have hβ : ∀ j, key n L A T u₀ j ≤ 1 := fun j => by
      unfold key; split_ifs; exacts [bit_le_one u₀ j, zero_le_one]
    have h := sum_psiJ_lower hPNT hC hc₃ hc₄ hq hkq hWt (key n L A T u₀) hβ
    have hpow : (2 : ℝ) ^ (L - (Wtop n L A T q₀).card) = 2 ^ w * (2 * 2 ^ (L - W.card)) := by
      rw [← pow_succ', ← pow_add]; congr 1
      have : W.card ≤ L := by
        have := card_le_card (filter_subset (fun j => InWplus n L A T j) (range L))
        rw [card_range] at this; exact this
      omega
    have hp : (0 : ℝ) < 2 ^ w := by positivity
    have hp1 : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    rw [hpow] at h
    have key1 : 2 * (2 : ℝ) ^ (L - W.card) - (1 + 2 ^ q₀ * EJq L C c₄) ≤
        (2 ^ w * (2 * 2 ^ (L - W.card)) - 1 - 2 ^ q₀ * EJq L C c₄) / 2 ^ w := by
      rw [le_div_iff₀ hp]
      have : 0 ≤ 1 + 2 ^ q₀ * EJq L C c₄ := by positivity
      nlinarith
    refine key1.trans ?_
    rw [div_le_iff₀ hp, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hp.ne']
    unfold EJq; exact h
  have hcardG := card_good_eq (n := n) (A := A) (T := T) (by omega) hT
  have hSumMlow : 2 * (G.card : ℝ) - V.card * (1 + 2 ^ q₀ * EJq L C c₄) ≤
      ∑ v ∈ V, 1 / 2 ^ w * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L A T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) := by
    refine le_trans ?_ (sum_le_sum hMlow)
    rw [sum_const, nsmul_eq_mul]
    have : (G.card : ℝ) = V.card * 2 ^ (L - W.card) := by exact_mod_cast hcardG
    rw [this]; ring_nf; rfl
  have hSumMup := sum_Mv_le (n := n) (L := L) (A := A) (T := T) (μ := μ) (q₀ := q₀) hL1 hT hq
    hsplit' G (fun u hu => (mem_filter.1 hu).2.1)
  have hSumS : ∑ v ∈ V, ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L A T u = v), Λ u ≤
      6 * 2 ^ L := by
    refine (sum_classes_le V (fun u => Λ u) (fun _ => vonMangoldt_nonneg)).trans ?_
    rw [← Ioc_zero_eq_Icc]
    refine (sum_vonMangoldt_le_six _).trans ?_
    have : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by omega : n - 1 ≤ 2 ^ L)
    linarith
  have hcls := sum_classes_le (n := n) (L := L) (A := A) (T := T) V
    (fun u => if Dfun n u = 0 then Λ u else 0)
    (fun u => by split_ifs; exacts [vonMangoldt_nonneg, le_rfl])
  have hE30 : 0 ≤ E3 := by rw [hE3]; unfold E3q; positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have heη0 : 0 ≤ eη := (Real.exp_pos _).le
  have e1 := mul_le_mul_of_nonneg_left hSumMlow hcm
  have e2 := mul_le_mul_of_nonneg_left hSumS (mul_nonneg ha0 hb0)
  have e3 := mul_le_mul_of_nonneg_left hSumMup (by positivity : (0 : ℝ) ≤ a * 4 * E3 + eη)
  have eqT : cm * (2 * (G.card : ℝ) - V.card * (1 + 2 ^ q₀ * EJq L C c₄)) -
      a * (b * (6 * 2 ^ L) + V.card * (L + E12 + L * Real.log 2) + 4 * E3 * (6 * 2 ^ L)) -
      V.card * EL - eη * (6 * 2 ^ L) =
      cm * (2 * (G.card : ℝ) - V.card * (1 + 2 ^ q₀ * EJq L C c₄)) -
      (a * b) * (6 * 2 ^ L) - (a * 4 * E3 + eη) * (6 * 2 ^ L) -
      V.card * (a * L + a * E12 + a * (L * Real.log 2) + EL) := by ring
  rw [eqT]
  linarith

/-! ### The good `u`, the choice of `μ`, and Theorem R⁺ for one `n` -/

open Classical in
/-- **The good `u`** (with free ends): by Lemma `lem:parity` and the count before
`lem:e2c-collars`, `2^L ≤ 16 (#{odd u ≤ n in 𝒞, D(u) even} + r 2^{L-T})`, `r` the number of runs
of `M`. -/
theorem count_good_plus {n : ℕ} (hn : 2 ≤ n) (hmer : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1)
    (hpow : ¬ ∃ j, n = 4 ^ j) (A T : ℕ) :
    2 ^ n.size ≤ 16 * (((range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even (Dfun n u) ∧ InCplus n n.size A T u)).card +
      ((range n.size).filter (fun k => IsRunStartA n A k ∧ k < n.size - A)).card *
        2 ^ (n.size - T)) := by
  have hpar := lemma_parity_III hn hmer hpow
  have hnL : n < 2 ^ n.size := Nat.lt_size_self n
  have hsplit := card_filter_add_card_filter_not (s := (range (n + 1)).filter
    (fun u => u % 2 = 1 ∧ Even (Dfun n u))) (fun u => InCplus n n.size A T u)
  have hbad : ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u))).filter
      (fun u => ¬ InCplus n n.size A T u) ⊆
        (range (2 ^ n.size)).filter (fun u => ¬ InCplus n n.size A T u) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2⟩
  have hbadc := (card_le_card hbad).trans (card_not_InCplus_le n n.size A T)
  have hgood : ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u))).filter
      (fun u => InCplus n n.size A T u) = (range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even (Dfun n u) ∧ InCplus n n.size A T u) := by
    rw [filter_filter]; congr 1; ext u; tauto
  rw [hgood] at hsplit
  have : (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u)) =
      (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u))) := rfl
  rw [← this] at hpar
  omega

open Classical in
/-- At most `2^{|W|}` patterns. -/
theorem card_keys_le (n L A T : ℕ) (G : Finset ℕ) :
    (G.image (key n L A T)).card ≤ 2 ^ (Wset n L A T).card := by
  have hsub : G.image (key n L A T) ⊆ (Wset n L A T).powerset.image
      (fun S : Finset ℕ => fun j => if j ∈ S then 1 else 0) := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := mem_image.1 hv
    rw [mem_image]
    refine ⟨(Wset n L A T).filter (fun j => bit u j = 1), mem_powerset.2 (filter_subset _ _), ?_⟩
    funext j
    simp only [key, mem_filter]
    by_cases hj : j ∈ Wset n L A T
    · rw [if_pos hj]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with h | h
      · rw [if_neg (by rintro ⟨-, h'⟩; omega), h]
      · rw [if_pos ⟨hj, h⟩, h]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  calc (G.image (key n L A T)).card ≤ ((Wset n L A T).powerset.image
        (fun S : Finset ℕ => fun j => if j ∈ S then 1 else 0)).card := card_le_card hsub
    _ ≤ (Wset n L A T).powerset.card := card_image_le
    _ = 2 ^ (Wset n L A T).card := card_powerset _

open Classical in
/-- `|I′| ≥ (λ₀ - μ) - |W|` (for `λ₀ ≤ L`). -/
theorem card_Iset_ge {n L A T μ lam0 : ℕ} (hlam : lam0 ≤ L) :
    lam0 - μ ≤ (Iset n L A T μ lam0).card + (Wset n L A T).card := by
  have h := card_filter_add_card_filter_not (s := Ico μ lam0) (fun j => ¬ InWplus n L A T j)
  rw [Nat.card_Ico] at h
  have hsub : (Ico μ lam0).filter (fun j => ¬ ¬ InWplus n L A T j) ⊆ Wset n L A T := by
    intro j hj
    simp only [mem_filter, mem_Ico, not_not] at hj
    simp only [Wset, mem_filter, mem_range]
    exact ⟨by omega, hj.2⟩
  have := card_le_card hsub
  simp only [Iset]
  omega

/-- **Every position of `W` lies low or at the top** (the paper: "for `i ≥ 2` either
`K_i ⊂ {0, …, λ₀-1}` or `K_i ⊂ Q`", with the `A` lowest positions and `K_1` below `λ₀` and the `A`
highest positions in `Q`): if no run start `k` of `M` with `A < k < L - A` lies in the window
`λ₀ - T < k`, `4k < 4L - μ`, and `A + T ≤ λ₀`, `A ≤ q₀ ≤ μ ≤ 4q₀`. -/
theorem W_low_or_top {n L A T μ q₀ : ℕ} (hAT : A + T ≤ L - μ) (hAq : A ≤ q₀) (hq0 : q₀ ≤ μ)
    (hq : μ ≤ 4 * q₀)
    (hfree : ∀ k, IsRunStartA n A k → A < k → k < L - A →
      ¬ (L - μ < k + T ∧ 4 * k < 4 * L - μ)) :
    ∀ j < L, InWplus n L A T j → j < L - μ ∨ L - q₀ ≤ j := by
  intro j hjL hj
  rcases hj with h | h | ⟨k, hk, hkj, hjk, -⟩
  · left; omega
  · right; omega
  · rcases hk with rfl | ⟨hAk, hne⟩
    · left; omega
    · by_cases hkL : k < L - A
      · have := hfree k (Or.inr ⟨hAk, hne⟩) hAk hkL
        rw [not_and_or] at this
        rcases this with h | h
        · left; omega
        · right; omega
      · right; omega

open Classical in
/-- **The choice of `μ`** (Section `sec:e2c-ends`, "Parameters"): if the digits of `n` at `M` form at
most `r₀` runs, `A < L - A` and `μ₀ ≥ T`, some `μ = 8^t μ₀` with `t < r₀` has no run start `k` of
`M` with `A < k < L - A` in the window `L - μ < k + T`, `4k < 4L - μ`. -/
theorem choose_mu {n L A T r₀ μ₀ : ℕ}
    (hr : ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card ≤ r₀)
    (hAL : A < L - A) (hμ₀ : T ≤ μ₀) :
    ∃ t < r₀, ∀ k, IsRunStartA n A k → A < k → k < L - A →
      ¬ (L - 8 ^ t * μ₀ < k + T ∧ 4 * k < 4 * L - 8 ^ t * μ₀) := by
  set S := (range L).filter (fun k => IsRunStartA n A k ∧ k < L - A ∧ A < k) with hS
  have hA0 : A ∈ (range L).filter (fun k => IsRunStartA n A k ∧ k < L - A) :=
    mem_filter.2 ⟨mem_range.2 (by omega), Or.inl rfl, hAL⟩
  have hSsub : S ⊆ ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).erase A := by
    intro k hk
    rw [hS, mem_filter] at hk
    rw [mem_erase, mem_filter]
    exact ⟨by omega, hk.1, hk.2.1, hk.2.2.1⟩
  have hScard : S.card < r₀ := by
    have h1 := card_le_card hSsub
    rw [card_erase_of_mem hA0] at h1
    have : 1 ≤ ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card :=
      card_pos.2 ⟨A, hA0⟩
    omega
  obtain ⟨t, ht, hmiss⟩ := exists_missed hScard
    (fun t => {k | L - 8 ^ t * μ₀ < k + T ∧ 4 * k < 4 * L - 8 ^ t * μ₀}) (by
      intro t t' ht ht' hne
      rw [Set.disjoint_left]
      rintro k ⟨h1, h2⟩ ⟨h1', h2'⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h8 : 8 * (8 ^ t * μ₀) ≤ 8 ^ t' * μ₀ := by
          rw [← mul_assoc, ← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt)
        have hT8 : T ≤ 8 ^ t * μ₀ := hμ₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
        omega
      · have h8 : 8 * (8 ^ t' * μ₀) ≤ 8 ^ t * μ₀ := by
          rw [← mul_assoc, ← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt)
        have hT8 : T ≤ 8 ^ t' * μ₀ := hμ₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
        omega)
  refine ⟨t, ht, fun k hk hAk hkL hwin => ?_⟩
  exact hmiss k (mem_filter.2 ⟨mem_range.2 (by omega), hk, hkL, hAk⟩) hwin

/-- The explicit lower bound of Theorem R⁺ for one `n` (with `|G| ≥ 2^L/16 - r 2^{L-T}` and
`|V| ≤ 2^{|W|}` inserted). -/
noncomputable def LBRp (L T μ q₀ K wc wm ℓ r n : ℕ) (η t B c₁ K₁ C c₄ : ℝ) : ℝ :=
  (1 - 2 * ((wc + 2 * μ : ℕ) : ℝ) * (((wc + 2 * μ : ℕ) : ℝ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r * 2 ^ (L - T)) - 2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12p L (L - μ) wm ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η t * (6 * 2 ^ L)) -
    2 ^ wc * ELp L wm n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) * (6 * 2 ^ L)

open Classical in
/-- **Theorem R⁺ for one `n`, from explicit inequalities** (the analogue of `theoremR_core`): with
`2A ≤ L`, `A ≤ q₀ ≤ μ ≤ 4q₀`, `A + T ≤ λ₀ = L - μ`, `μ` chosen as in `choose_mu`, the
parameters `η`, `t`, `K` and `B` (the bound of Lemma `lem:transfer2`, which comes from P2 and
PNT2), and the explicit bound `LBRp` exceeding `2^L/(12√L)` plus the prime powers, the conclusion
of Theorem `thm:e2c-Rplus` holds for `n`. -/
theorem theoremRplus_core {c₁ K₁ C₂ c₃ c₄ C : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁)
    (hc₁ : 0 ≤ c₁) (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C)
    (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄) {n A T μ q₀ K : ℕ} {η t : ℝ}
    (hn3 : 3 ≤ n) (hmer : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) (hpow : ¬ ∃ j, n = 4 ^ j)
    (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ) (hμq : μ ≤ 4 * q₀) (hAq : A ≤ q₀)
    (hAT : A + T ≤ n.size - μ) (hAL : 2 * A ≤ n.size)
    (hfree : ∀ k, IsRunStartA n A k → A < k → k < n.size - A →
      ¬ (n.size - μ < k + T ∧ 4 * k < 4 * n.size - μ))
    (hμexp : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (n.size * Real.log 2 / 2)))
    (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t)
    (hbig : (Wset n n.size A T).card + 2 * μ ≤ (Iset n n.size A T μ (n.size - μ)).card)
    (hcm : 0 ≤ (1 - 2 * (((Wset n n.size A T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size A T).card + 2 * μ : ℕ) + 1) / (Iset n n.size A T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n n.size A T μ (n.size - μ)).card + 2))
    (hfinal : (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBRp n.size T μ q₀ K (Wset n n.size A T).card (Wmid n n.size A T).card
        (Iset n n.size A T μ (n.size - μ)).card
        ((range n.size).filter (fun k => IsRunStartA n A k ∧ k < n.size - A)).card n
        η t (max (max (2 * n.size * Real.log 2) (2 ^ μ * (C * 2 ^ n.size *
          Real.exp (-(c₄ * Real.sqrt (n.size * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ n.size)) +
          n.size * Real.log 2)) (2 * (C₂ * (n.size : ℝ) ^ 4 * (2 ^ n.size / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ n.size) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ n.size) *
          Real.sqrt (2 ^ (n.size - μ)))))) c₁ K₁ C c₄) :
    (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p := by
  set L := n.size with hLdef
  set B : ℝ := max (max (2 * L * Real.log 2) (2 ^ μ * (C * 2 ^ L *
          Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) +
          L * Real.log 2)) (2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ L) * Real.sqrt (2 ^ (L - μ))))) with hBdef
  have hlam1 : 1 ≤ L - μ := by omega
  have hsplit := W_low_or_top (n := n) (L := L) (A := A) (T := T) (μ := μ) (q₀ := q₀) hAT hAq
    hq0 hμq hfree
  have hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hμ1) hμexp
  have hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ L → ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ (L - μ)) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (L - μ) F‖ ≤ M * B :=
    fun y x hyx hx F M hF => transfer hPNT hC hc₃ hc₄ hP2 hC₂ hlam1 hyx hx hμexp
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) hF
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hbf := bound_fixed_n_plus hP1 hK₁ hc₁ hPNT hC hc₃ hc₄ hn3 hT hμ1 hq0 (by omega) hAL
    (by omega) hsplit hkq hB0 hTr hη hη1 ht K hbig hcm
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
    InCplus n L A T u) with hG
  have hcg := count_good_plus (by omega) hmer hpow A T
  set r := ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card with hr
  have hcgR : (2 : ℝ) ^ L ≤ 16 * ((G.card : ℝ) + r * 2 ^ (L - T)) := by
    have : 2 ^ L ≤ 16 * (G.card + r * 2 ^ (L - T)) := hcg
    exact_mod_cast this
  have hV := card_keys_le n L A T G
  have hVR : ((G.image (key n L A T)).card : ℝ) ≤ 2 ^ (Wset n L A T).card := by
    exact_mod_cast hV
  set cm : ℝ := (1 - 2 * (((Wset n L A T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n L A T).card + 2 * μ : ℕ) + 1) / (Iset n L A T μ (L - μ)).card) /
        Real.sqrt (2 * (Iset n L A T μ (L - μ)).card + 2) with hcmdef
  set f : ℝ := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) with hf
  have hf0 : 0 ≤ f := by positivity
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hE12 : 0 ≤ E12p L (L - μ) (Wmid n L A T).card (Iset n L A T μ (L - μ)).card q₀ K η B := by
    unfold E12p; positivity
  have hEL : 0 ≤ ELp L (Wmid n L A T).card n c₁ K₁ η := by
    unfold ELp
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ 1 + 2 ^ q₀ * EJq L C c₄)) hcm
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ L + E12p L (L - μ) (Wmid n L A T).card
      (Iset n L A T μ (L - μ)).card q₀ K η B + L * Real.log 2)) hf0
  have h5 := mul_le_mul_of_nonneg_right hVR hEL
  have h2 : cm * (2 * ((2 : ℝ) ^ L / 16 - r * 2 ^ (L - T))) ≤ cm * (2 * (G.card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcm
    linarith
  have hpr := primes_from_Lambda n
  have hnp := sum_nonprime_Icc (n - 1)
  unfold LBRp at hfinal
  linarith

end D5RplusThm
end DigitSums

#print axioms DigitSums.D5RplusThm.hasExp_interval
#print axioms DigitSums.D5RplusThm.hasExp_block
#print axioms DigitSums.D5RplusThm.hasExp_class
#print axioms DigitSums.D5RplusThm.hasExp_Plow
#print axioms DigitSums.D5RplusThm.class_facts
#print axioms DigitSums.D5RplusThm.card_Wmid_le
#print axioms DigitSums.D5RplusThm.small_freq_class_density
#print axioms DigitSums.D5RplusThm.pattern_estimate_plus
#print axioms DigitSums.D5RplusThm.sum_Mv_le
#print axioms DigitSums.D5RplusThm.bound_fixed_n_plus
#print axioms DigitSums.D5RplusThm.count_good_plus
#print axioms DigitSums.D5RplusThm.W_low_or_top
#print axioms DigitSums.D5RplusThm.choose_mu
#print axioms DigitSums.D5RplusThm.theoremRplus_core
