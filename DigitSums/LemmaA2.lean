import DigitSums.LemmaA1
import DigitSums.FiniteClass3

/-!
# Paper III, Lemma A, part (A2): a Fourier bound uniform in `n`, `Q`, the dilation and the rotation

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:A`, Lemma A (A2).

With `f(u) = e(α [s(u) - s((n - u) mod 2^Q)])` (`fA`, `LemmaA1.lean`) and `0 ≤ n < 2^Q`: for all
`κ ≥ 0`, `λ` and real `t`,
`|Σ_{u < 2^λ} f(u 2^κ) e(-u t)| ≤ 2^λ (1 - 0.13 ‖2α‖²)^{⌊λ/4⌋ - 1}` (`lemmaA2`; `‖·‖` the distance
to the nearest integer, `dnorm`; natural subtraction in the exponent). The paper states it for
`λ ≥ 1`.

The proof is the paper's. Step 1 (`fA_dilate`): `f(u 2^κ) = e(-α s(n mod 2^κ)) g(u)`, `g` the
function `f` for `Q' = Q - κ` and `N' = ⌊n/2^κ⌋`. Case `λ ≤ Q'` (`A2_low`): with
`m = N' mod 2^λ`, the digit sum of `(N' - u) mod 2^{Q'}` is that of `v = (m - u) mod 2^λ` plus a
constant that depends only on the last carry (`s_RQ_split`), so the sum splits along the chain of
carries into the two sums `Ssum` of Paper IIa's Lemma 5 and is at most `2^λ T_λ`, the mass of the
chain (`norm_Ssum_le`); of two consecutive positions one is good (`‖2α - 2^j t‖ ≥ ‖2α‖/3`), so
every window of four positions has a good pair, and `Tm_blocks` (the window lemma) gives the factor
`1 - (1 - cos(π‖2α‖/3))/4 ≤ 1 - 0.13 ‖2α‖²` per window (`one_sub_cos_ge`, from Mathlib's
`Real.cos_bound`). Instead of the paper's set `G` meeting `{0,1}`, `{1,2}`, `{2,3}`, the window
lemma here (`Tm_block`) uses a pair of good positions at distance 1 or 2 inside each window. This
case gives the exponent `⌊λ/4⌋`; the `- 1` comes only from the case `λ > Q'`.
Case `λ > Q'`: `u = u₀ + 2^{Q'} u₁` and the sum factors into the case `λ = Q'`
and `∏_{j<λ-Q'} (1 + e(α - 2^{j+Q'} t))`, where of two consecutive `j` one has
`‖α - 2^{j+Q'} t‖ ≥ ‖α‖/3 ≥ ‖2α‖/6` (`prod_pairs_le`).
-/

namespace DigitSums

open Finset

/-! ### Preliminaries -/

/-- **Lemma 1 (b)** for every `x < 2^L` (no `x ≤ M`): `s(x) - s(y) = Σ_{j stuck} (2 ε_j - 1)`,
`y = ychain`. -/
theorem chain_b_gen {M x L : ℕ} (hx : x < 2 ^ L) :
    (s x : ℤ) - s (ychain M x L) = Dst M x L := by
  rw [Dst_eq_filter, s_ychain, s_eq_sum_bit hx, Finset.sum_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have := bit_le_one x j
  unfold ybit
  split_ifs <;> omega

theorem s_two_pow_sub_one (k : ℕ) : s (2 ^ k - 1) = k := by
  have := s_add_eq_of_add_eq_two_pow_sub_one (k := k) (a := 2 ^ k - 1) (b := 0) (by simp)
  simpa [s] using this

theorem s_mul_two_pow (u κ : ℕ) : s (u * 2 ^ κ) = s u := by
  have := s_add_two_pow_mul (show 0 < 2 ^ κ by positivity) u
  rw [zero_add, mul_comm] at this
  rw [this]; simp [s]

/-- `|cos π v| ≤ cos π a` for `0 ≤ a ≤ ‖v‖`. -/
theorem abs_cos_le_cos_of_dnorm {v a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ dnorm v) :
    |Real.cos (Real.pi * v)| ≤ Real.cos (Real.pi * a) := by
  set k := round v
  set δ := v - k with hδ
  have hδabs : |δ| = dnorm v := rfl
  have hhalf : |δ| ≤ 1 / 2 := abs_sub_round v
  have hcos : Real.cos (Real.pi * v) = (-1) ^ k * Real.cos (Real.pi * δ) := by
    rw [← Real.cos_add_int_mul_pi]; congr 1; rw [hδ]; ring
  rw [hcos, abs_mul, abs_neg_one_zpow, one_mul,
    ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  have hnn : 0 ≤ Real.cos (Real.pi * |δ|) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, abs_nonneg δ]
  rw [abs_of_nonneg hnn]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith [Real.pi_pos]
  · rw [hδabs]; nlinarith [Real.pi_pos]

/-- `1 - cos(π y/3) ≥ 0.52 y²` for `0 ≤ y ≤ 1/2` (the paper: `≥ 0.535 y²`). -/
theorem one_sub_cos_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    0.52 * y ^ 2 ≤ 1 - Real.cos (Real.pi * (y / 3)) := by
  set z := Real.pi * (y / 3) with hz
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 0.53 := by rw [hz]; nlinarith
  have hzabs : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith
  have hb := Real.cos_bound hzabs
  rw [abs_of_nonneg hz0] at hb
  have hcos : Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 * (5 / 96) := by
    have := (abs_le.1 hb).2; linarith
  have hz2 : z ^ 2 ≤ 0.281 := by nlinarith
  have hpi_sq : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hz2y : 1.09 * y ^ 2 ≤ z ^ 2 := by
    rw [hz, mul_pow, div_pow]
    have : (0 : ℝ) ≤ y ^ 2 := sq_nonneg y
    nlinarith
  have hz4 : z ^ 4 ≤ 0.281 * z ^ 2 := by nlinarith [sq_nonneg z]
  nlinarith

/-- Of two consecutive positions one is good: if `a = 2x - y` then `‖a‖/3 ≤ ‖x‖` or
`‖a‖/3 ≤ ‖y‖`. -/
theorem good_of_pair {a x y : ℝ} (h : a = 2 * x - y) :
    dnorm a / 3 ≤ dnorm x ∨ dnorm a / 3 ≤ dnorm y := by
  by_contra hc
  push Not at hc
  have h1 := dnorm_sub_le (2 * x) y
  have h2 := dnorm_two_mul_le x
  rw [← h] at h1
  linarith [hc.1, hc.2]

/-- A product of factors in `[0, 1]`, of every two consecutive of which one is at most `B`. -/
theorem prod_pairs_le (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ j, a j ≤ B ∨ a (j + 1) ≤ B) (k : ℕ) : ∏ j ∈ range k, a j ≤ B ^ (k / 2) := by
  have hp : ∀ p, ∏ j ∈ range (2 * p), a j ≤ B ^ p := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, prod_range_succ, prod_range_succ, mul_assoc,
        pow_succ]
      have hab : a (2 * p) * a (2 * p + 1) ≤ B := by
        rcases hpair (2 * p) with h | h
        · calc a (2 * p) * a (2 * p + 1) ≤ B * 1 :=
                mul_le_mul h (h1 _) (h0 _) hB
            _ = B := mul_one B
        · calc a (2 * p) * a (2 * p + 1) ≤ 1 * B := mul_le_mul (h1 _) h (h0 _) zero_le_one
            _ = B := one_mul B
      exact mul_le_mul ih hab (mul_nonneg (h0 _) (h0 _)) (pow_nonneg hB _)
  have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [hk, h, add_zero]; simpa using hp (k / 2)
  · rw [hk, h, prod_range_succ]
    calc (∏ j ∈ range (2 * (k / 2)), a j) * a (2 * (k / 2)) ≤ B ^ (k / 2) * 1 :=
          mul_le_mul (hp _) (h1 _) (h0 _) (pow_nonneg hB _)
      _ = B ^ ((2 * (k / 2) + 1) / 2) := by rw [mul_one]; congr 1; omega

/-- `Σ_{u < A c} F(u) = Σ_{j < c} Σ_{i < A} F(i + A j)`. -/
theorem sum_range_mul_split (A c : ℕ) (F : ℕ → ℂ) :
    ∑ u ∈ range (A * c), F u = ∑ j ∈ range c, ∑ i ∈ range A, F (i + A * j) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl; intro i _; rw [add_comm]

/-! ### Step 1: dilation -/

/-- `(a + b X) mod (b c) = a + b (X mod c)` for `0 ≤ a < b`. -/
theorem emod_mul_add {a b c X : ℤ} (ha0 : 0 ≤ a) (hab : a < b) (hc : 0 < c) :
    (a + b * X) % (b * c) = a + b * (X % c) := by
  have hb : 0 < b := by linarith
  have hX : X % c + c * (X / c) = X := by
    have := Int.emod_add_ediv_mul X c; rw [mul_comm] at this; exact this
  have hr0 : 0 ≤ X % c := Int.emod_nonneg _ hc.ne'
  have hr1 : X % c < c := Int.emod_lt_of_pos _ hc
  rw [show a + b * X = (a + b * (X % c)) + (b * c) * (X / c) by linear_combination (-b) * hX,
    Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt
  · positivity
  · have : b * (X % c) ≤ b * (c - 1) := mul_le_mul_of_nonneg_left (by linarith) hb.le
    nlinarith

/-- **Step 1**: `f(u 2^κ) = e(-α s(n mod 2^κ)) g(u)`, `g` the `f` of `Q - κ` and `⌊n/2^κ⌋`. -/
theorem fA_dilate {Q n : ℕ} (hn : n < 2 ^ Q) (α : ℝ) (κ u : ℕ) :
    fA Q n α (u * 2 ^ κ) = ee (-(α * s (n % 2 ^ κ))) * fA (Q - κ) (n / 2 ^ κ) α u := by
  unfold fA DQ
  rw [s_mul_two_pow, ← ee_add]
  congr 1
  rcases lt_or_ge κ Q with hκ | hκ
  · -- `R(u 2^κ) = n₀ + 2^κ R'(u)`
    set n0 := n % 2 ^ κ with hn0
    set N1 := n / 2 ^ κ with hN1
    have hn0lt : n0 < 2 ^ κ := Nat.mod_lt n (by positivity)
    have hR : RQ Q n (u * 2 ^ κ) = n0 + 2 ^ κ * RQ (Q - κ) N1 u := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, Nat.cast_mul, RQ_cast, RQ_cast]
      have hsub : (n : ℤ) - ↑(u * 2 ^ κ) = (n0 : ℤ) + 2 ^ κ * ((N1 : ℤ) - u) := by
        have : (n : ℤ) = n0 + 2 ^ κ * N1 := by exact_mod_cast (Nat.mod_add_div n (2 ^ κ)).symm
        rw [this]; push_cast; ring
      have hQ : (2 : ℤ) ^ Q = 2 ^ κ * 2 ^ (Q - κ) := by rw [← pow_add]; congr 1; omega
      rw [hsub, hQ, emod_mul_add (by positivity) (by exact_mod_cast hn0lt) (by positivity)]
      push_cast; ring
    rw [hR, s_add_two_pow_mul hn0lt]
    push_cast; ring
  · -- `κ ≥ Q`: everything is `n`
    have h2 : n < 2 ^ κ := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ)
    have hR : RQ Q n (u * 2 ^ κ) = n := by
      rw [RQ_congr (y := 0) (by
        rw [Nat.zero_mod]; apply Nat.mod_eq_zero_of_dvd
        exact Dvd.dvd.mul_left (pow_dvd_pow 2 hκ) _)]
      apply Nat.cast_injective (R := ℤ)
      rw [RQ_cast]; push_cast; rw [sub_zero]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)
    have hR0 : RQ (Q - κ) (n / 2 ^ κ) u = 0 := by
      rw [show Q - κ = 0 by omega, Nat.div_eq_of_lt h2]
      unfold RQ; simp
    have hs0 : s 0 = 0 := by simp [s]
    rw [hR, hR0, Nat.mod_eq_of_lt h2, hs0]
    push_cast; ring

/-! ### The case `λ ≤ Q'` -/

/-- The digit sum of `(N' - u) mod 2^{Q'}` along the chain with `m = N' mod 2^λ`. -/
theorem s_RQ_split {Q' N' lam u : ℕ} (hlamQ : lam ≤ Q') (hN : N' < 2 ^ Q') (hu : u < 2 ^ lam) :
    (s (RQ Q' N' u) : ℤ) = s (ychain (N' % 2 ^ lam) u lam) +
      (if carry (N' % 2 ^ lam) u lam = 0 then (s (N' / 2 ^ lam) : ℤ)
        else if 1 ≤ N' / 2 ^ lam then (s (N' / 2 ^ lam - 1) : ℤ) else ((Q' - lam : ℕ) : ℤ)) := by
  set m := N' % 2 ^ lam with hm
  set H := N' / 2 ^ lam with hH
  set v := ychain m u lam with hv
  have hmlt : m < 2 ^ lam := Nat.mod_lt _ (by positivity)
  have hvlt : v < 2 ^ lam := ychain_lt m u lam
  have ha := chain_a hu hmlt
  rw [← hv] at ha
  have hNe : N' = m + 2 ^ lam * H := (Nat.mod_add_div N' (2 ^ lam)).symm
  have hNeZ : (N' : ℤ) = m + 2 ^ lam * H := by exact_mod_cast hNe
  have hNQ : (N' : ℤ) < 2 ^ Q' := by exact_mod_cast hN
  have hc := carry_le_one m u lam
  have hQ : (2 : ℤ) ^ lam * 2 ^ (Q' - lam) = 2 ^ Q' := by rw [← pow_add]; congr 1; omega
  have hvZ : (v : ℤ) < 2 ^ lam := by exact_mod_cast hvlt
  rcases (by omega : carry m u lam = 0 ∨ carry m u lam = 1) with h0 | h1
  · rw [h0, mul_zero, add_zero] at ha
    have haZ : (u : ℤ) + v = m := by exact_mod_cast ha
    have hR : RQ Q' N' u = v + 2 ^ lam * H := by
      apply Nat.cast_injective (R := ℤ)
      rw [RQ_cast, show (N' : ℤ) - u = v + 2 ^ lam * H by linarith]
      push_cast
      apply Int.emod_eq_of_lt (by positivity)
      have : (0 : ℤ) ≤ u := by positivity
      linarith
    simp only [h0, ↓reduceIte]
    rw [hR, s_add_two_pow_mul hvlt]; push_cast; ring
  · rw [h1, mul_one] at ha
    have haZ : (u : ℤ) + v = m + 2 ^ lam := by exact_mod_cast ha
    simp only [h1, one_ne_zero, ↓reduceIte]
    rcases Nat.eq_zero_or_pos H with hH0 | hH1
    · have hn1 : ¬ 1 ≤ H := by omega
      simp only [hn1, ↓reduceIte]
      have hpos : 1 ≤ 2 ^ (Q' - lam) := Nat.one_le_two_pow
      have hposZ : (1 : ℤ) ≤ 2 ^ (Q' - lam) := by exact_mod_cast hpos
      have hR : RQ Q' N' u = v + 2 ^ lam * (2 ^ (Q' - lam) - 1) := by
        apply Nat.cast_injective (R := ℤ)
        have hH0Z : (H : ℤ) = 0 := by exact_mod_cast hH0
        rw [RQ_cast, show (N' : ℤ) - u = (v + 2 ^ lam * (2 ^ (Q' - lam) - 1)) + 2 ^ Q' * (-1) by
          rw [← hQ, hNeZ, hH0Z]; linarith, Int.add_mul_emod_self_left]
        push_cast [Nat.cast_sub hpos]
        apply Int.emod_eq_of_lt
        · have : (0 : ℤ) ≤ 2 ^ lam := by positivity
          nlinarith
        · rw [← hQ]; nlinarith
      rw [hR, s_add_two_pow_mul hvlt, s_two_pow_sub_one]; push_cast; ring
    · have h1H : 1 ≤ H := hH1
      simp only [h1H, ↓reduceIte]
      have hR : RQ Q' N' u = v + 2 ^ lam * (H - 1) := by
        apply Nat.cast_injective (R := ℤ)
        rw [RQ_cast, show (N' : ℤ) - u = v + 2 ^ lam * ((H : ℤ) - 1) by linarith]
        push_cast [Nat.cast_sub h1H]
        apply Int.emod_eq_of_lt
        · have : (1 : ℤ) ≤ H := by exact_mod_cast h1H
          have : (0 : ℤ) ≤ 2 ^ lam := by positivity
          nlinarith
        · have : (0 : ℤ) ≤ u := by positivity
          linarith
      rw [hR, s_add_two_pow_mul hvlt]; push_cast; ring

/-- The sum is at most the two amplitudes of the chain with `m = N' mod 2^λ`. -/
theorem sum_le_Ssum {Q' N' lam : ℕ} (hlamQ : lam ≤ Q') (hN : N' < 2 ^ Q') (α t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t))‖ ≤
      ‖Ssum (N' % 2 ^ lam) α (-t) lam 0‖ + ‖Ssum (N' % 2 ^ lam) α (-t) lam 1‖ := by
  set m := N' % 2 ^ lam with hm
  set H := N' / 2 ^ lam with hH
  set C0 : ℝ := (s H : ℝ) with hC0
  set C1 : ℝ := if 1 ≤ H then (s (H - 1) : ℝ) else ((Q' - lam : ℕ) : ℝ) with hC1
  -- the summand along the chain
  have hterm : ∀ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
      (if carry m u lam = 0 then ee (-(α * C0)) * ee (α * (Dst m u lam : ℝ) + (-t) * u) else 0) +
      (if carry m u lam = 1 then ee (-(α * C1)) * ee (α * (Dst m u lam : ℝ) + (-t) * u)
        else 0) := by
    intro u hu
    have hu' : u < 2 ^ lam := mem_range.1 hu
    have hsplit := s_RQ_split hlamQ hN hu'
    have hb := chain_b_gen (M := m) hu'
    have hc := carry_le_one m u lam
    unfold fA DQ
    rcases (by omega : carry m u lam = 0 ∨ carry m u lam = 1) with h0 | h1
    · rw [ite_eq_left h0, ite_eq_right (show ¬ carry m u lam = 1 by omega), add_zero, ← ee_add,
        ← ee_add]
      rw [ite_eq_left h0] at hsplit
      exact congrArg ee (by
        have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + s H := by exact_mod_cast hsplit
        have hd : ((s u : ℤ) : ℝ) - s (ychain m u lam) = (Dst m u lam : ℝ) := by
          exact_mod_cast hb
        push_cast at hd ⊢
        rw [hs, hC0]; linear_combination α * hd)
    · rw [ite_eq_right (show ¬ carry m u lam = 0 by omega), ite_eq_left h1, zero_add, ← ee_add,
        ← ee_add]
      rw [ite_eq_right (show ¬ carry m u lam = 0 by omega)] at hsplit
      exact congrArg ee (by
        have hd : ((s u : ℤ) : ℝ) - s (ychain m u lam) = (Dst m u lam : ℝ) := by
          exact_mod_cast hb
        push_cast at hd ⊢
        rw [hC1]
        split_ifs at hsplit ⊢ with hH1
        · have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + s (H - 1) := by
            exact_mod_cast hsplit
          rw [hs]; linear_combination α * hd
        · have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + ((Q' - lam : ℕ) : ℝ) := by
            exact_mod_cast hsplit
          rw [hs]; linear_combination α * hd)
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hS : ∀ c, ∑ u ∈ range (2 ^ lam), (if carry m u lam = c then
      ee (-(α * (if c = 0 then C0 else C1))) * ee (α * (Dst m u lam : ℝ) + (-t) * u) else 0) =
      ee (-(α * (if c = 0 then C0 else C1))) * Ssum m α (-t) lam c := by
    intro c
    rw [Ssum, mul_sum]
    apply sum_congr rfl; intro u _
    split_ifs <;> simp
  have hS0 := hS 0
  have hS1 := hS 1
  simp only [↓reduceIte, one_ne_zero] at hS0 hS1
  rw [hS0, hS1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]

/-- **Case `λ ≤ Q'`**: `|Σ_{u < 2^λ} g(u) e(-u t)| ≤ 2^λ (1 - 0.13 ‖2α‖²)^{⌊λ/4⌋}`. -/
theorem A2_low {Q' N' lam : ℕ} (hlamQ : lam ≤ Q') (hN : N' < 2 ^ Q') (α t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t))‖ ≤
      2 ^ lam * (1 - 0.13 * dnorm (2 * α) ^ 2) ^ (lam / 4) := by
  set m := N' % 2 ^ lam with hm
  set H := N' / 2 ^ lam with hH
  set C0 : ℝ := (s H : ℝ) with hC0
  set C1 : ℝ := if 1 ≤ H then (s (H - 1) : ℝ) else ((Q' - lam : ℕ) : ℝ) with hC1
  -- the summand along the chain
  have hterm : ∀ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
      (if carry m u lam = 0 then ee (-(α * C0)) * ee (α * (Dst m u lam : ℝ) + (-t) * u) else 0) +
      (if carry m u lam = 1 then ee (-(α * C1)) * ee (α * (Dst m u lam : ℝ) + (-t) * u)
        else 0) := by
    intro u hu
    have hu' : u < 2 ^ lam := mem_range.1 hu
    have hsplit := s_RQ_split hlamQ hN hu'
    have hb := chain_b_gen (M := m) hu'
    have hc := carry_le_one m u lam
    unfold fA DQ
    rcases (by omega : carry m u lam = 0 ∨ carry m u lam = 1) with h0 | h1
    · rw [ite_eq_left h0, ite_eq_right (show ¬ carry m u lam = 1 by omega), add_zero, ← ee_add,
        ← ee_add]
      rw [ite_eq_left h0] at hsplit
      exact congrArg ee (by
        have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + s H := by exact_mod_cast hsplit
        have hd : ((s u : ℤ) : ℝ) - s (ychain m u lam) = (Dst m u lam : ℝ) := by
          exact_mod_cast hb
        push_cast at hd ⊢
        rw [hs, hC0]; linear_combination α * hd)
    · rw [ite_eq_right (show ¬ carry m u lam = 0 by omega), ite_eq_left h1, zero_add, ← ee_add,
        ← ee_add]
      rw [ite_eq_right (show ¬ carry m u lam = 0 by omega)] at hsplit
      exact congrArg ee (by
        have hd : ((s u : ℤ) : ℝ) - s (ychain m u lam) = (Dst m u lam : ℝ) := by
          exact_mod_cast hb
        push_cast at hd ⊢
        rw [hC1]
        split_ifs at hsplit ⊢ with hH1
        · have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + s (H - 1) := by
            exact_mod_cast hsplit
          rw [hs]; linear_combination α * hd
        · have hs : (s (RQ Q' N' u) : ℝ) = s (ychain m u lam) + ((Q' - lam : ℕ) : ℝ) := by
            exact_mod_cast hsplit
          rw [hs]; linear_combination α * hd)
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hS : ∀ c, ∑ u ∈ range (2 ^ lam), (if carry m u lam = c then
      ee (-(α * (if c = 0 then C0 else C1))) * ee (α * (Dst m u lam : ℝ) + (-t) * u) else 0) =
      ee (-(α * (if c = 0 then C0 else C1))) * Ssum m α (-t) lam c := by
    intro c
    rw [Ssum, mul_sum]
    apply sum_congr rfl; intro u _
    split_ifs <;> simp
  have hS0 := hS 0
  have hS1 := hS 1
  simp only [↓reduceIte, one_ne_zero] at hS0 hS1
  rw [hS0, hS1]
  have hB0 := norm_Ssum_le m α (-t) lam 0 (by norm_num)
  have hB1 := norm_Ssum_le m α (-t) lam 1 le_rfl
  -- the mass of the chain
  set y := dnorm (2 * α) with hy
  have hy0 : 0 ≤ y := dnorm_nonneg _
  have hy1 : y ≤ 1 / 2 := abs_sub_round _
  set κc := Real.cos (Real.pi * (y / 3)) with hκc
  have hκ0 : 0 ≤ κc := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  have hκ1 : κc ≤ 1 := Real.cos_le_one _
  have hgoodj : ∀ j, wgt α (-t) j ≤ κc ∨ wgt α (-t) (j + 1) ≤ κc := by
    intro j
    have hp := good_of_pair (a := 2 * α) (x := 2 * α + (-t) * 2 ^ j)
      (y := 2 * α + (-t) * 2 ^ (j + 1)) (by rw [pow_succ]; ring)
    rcases hp with h | h
    · left; exact abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hy] at h; linarith)
    · right; exact abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hy] at h; linarith)
  have hgood : ∀ a, ∃ j δ, (δ = 1 ∨ δ = 2) ∧ a ≤ j ∧ j + δ + 1 ≤ a + 4 ∧
      wgt α (-t) j ≤ κc ∧ wgt α (-t) (j + δ) ≤ κc := by
    intro a
    by_cases h1 : wgt α (-t) (a + 1) ≤ κc
    · rcases hgoodj (a + 2) with h2 | h2
      · refine ⟨a + 1, 1, Or.inl rfl, by omega, by omega, h1, ?_⟩
        have e : a + 1 + 1 = a + 2 := by omega
        rw [e]; exact h2
      · refine ⟨a + 1, 2, Or.inr rfl, by omega, by omega, h1, ?_⟩
        have e : a + 1 + 2 = a + 2 + 1 := by omega
        rw [e]; exact h2
    · have h0 : wgt α (-t) a ≤ κc := (hgoodj a).resolve_right h1
      have h2 : wgt α (-t) (a + 1 + 1) ≤ κc := (hgoodj (a + 1)).resolve_left h1
      refine ⟨a, 2, Or.inr rfl, le_rfl, by omega, h0, ?_⟩
      have e : a + 2 = a + 1 + 1 := by omega
      rw [e]; exact h2
  have hT := Tm_blocks m α (-t) hκ0 hκ1 4 hgood (lam / 4)
  have hTm : Tm m α (-t) lam ≤ (1 - (1 - κc) / 4) ^ (lam / 4) :=
    (Tm_antitone m α (-t) (Nat.div_mul_le_self lam 4)).trans hT
  have hbase : 1 - (1 - κc) / 4 ≤ 1 - 0.13 * y ^ 2 := by
    have := one_sub_cos_ge hy0 hy1; rw [← hκc] at this; linarith
  have hbase0 : 0 ≤ 1 - (1 - κc) / 4 := by linarith
  have hpow := pow_le_pow_left₀ hbase0 hbase (lam / 4)
  calc ‖ee (-(α * C0)) * Ssum m α (-t) lam 0 + ee (-(α * C1)) * Ssum m α (-t) lam 1‖
      ≤ ‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]
    _ ≤ 2 ^ lam * Bm m α (-t) lam 0 + 2 ^ lam * Bm m α (-t) lam 1 := add_le_add hB0 hB1
    _ = 2 ^ lam * Tm m α (-t) lam := by rw [Tm]; ring
    _ ≤ 2 ^ lam * (1 - (1 - κc) / 4) ^ (lam / 4) :=
        mul_le_mul_of_nonneg_left hTm (by positivity)
    _ ≤ 2 ^ lam * (1 - 0.13 * y ^ 2) ^ (lam / 4) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### The lemma -/

/-- **Lemma A (A2)** (Paper III): for `0 ≤ n < 2^Q`, all `κ`, `λ` and real `t`,
`|Σ_{u < 2^λ} f(u 2^κ) e(-u t)| ≤ 2^λ (1 - 0.13 ‖2α‖²)^{⌊λ/4⌋ - 1}`. -/
theorem lemmaA2 {Q n : ℕ} (hn : n < 2 ^ Q) (α : ℝ) (κ lam : ℕ) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (1 - 0.13 * dnorm (2 * α) ^ 2) ^ (lam / 4 - 1) := by
  set Q' := Q - κ with hQ'
  set N' := n / 2 ^ κ with hN'def
  have hN' : N' < 2 ^ Q' := by
    rcases lt_or_ge κ Q with hκ | hκ
    · rw [hN'def, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show Q - κ + κ = Q by omega]
      exact hn
    · rw [show Q' = 0 by omega, hN'def,
        Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ))]
      norm_num
  set y := dnorm (2 * α) with hy
  set B := 1 - 0.13 * y ^ 2 with hB
  have hy0 : 0 ≤ y := dnorm_nonneg _
  have hy1 : y ≤ 1 / 2 := abs_sub_round _
  have hB0 : 0 ≤ B := by nlinarith
  have hB1 : B ≤ 1 := by nlinarith
  -- step 1
  have hred : ∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (n % 2 ^ κ))) * ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; rw [fA_dilate hn]; ring
  rw [hred, norm_mul, norm_ee, one_mul]
  rcases le_or_gt lam Q' with hlam | hlam
  · calc _ ≤ 2 ^ lam * B ^ (lam / 4) := A2_low hlam hN' α t
      _ ≤ 2 ^ lam * B ^ (lam / 4 - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hB0 hB1 (Nat.sub_le _ _))
            (by positivity)
  · set k := lam - Q' with hk
    set θ : ℝ := -(2 ^ Q' * t) with hθ
    have hsplit : ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
        (∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))) *
          ∑ v ∈ range (2 ^ k), ee (α * s v + θ * v) := by
      rw [show 2 ^ lam = 2 ^ Q' * 2 ^ k by rw [← pow_add]; congr 1; omega, sum_range_mul_split,
        sum_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro v _
      have hi' : i < 2 ^ Q' := mem_range.1 hi
      have hf : fA Q' N' α (i + 2 ^ Q' * v) = fA Q' N' α i * ee (α * s v) := by
        unfold fA DQ
        rw [s_add_two_pow_mul hi', RQ_congr (y := i) (by rw [Nat.add_mul_mod_self_left]),
          ← ee_add]
        exact congrArg ee (by push_cast; ring)
      have he : ee (-(((i + 2 ^ Q' * v : ℕ) : ℝ) * t)) * ee (α * s v) =
          ee (-((i : ℝ) * t)) * ee (α * s v + θ * v) := by
        rw [← ee_add, ← ee_add]; exact congrArg ee (by rw [hθ]; push_cast; ring)
      rw [hf]
      linear_combination fA Q' N' α i * he
    rw [hsplit, norm_mul, sum_ee_digit, norm_prod]
    have h1 := A2_low (le_refl Q') hN' α t
    -- the product
    set z := dnorm α with hz
    have hz0 : 0 ≤ z := dnorm_nonneg _
    have hz1 : z ≤ 1 / 2 := abs_sub_round _
    have hyz : y ≤ 2 * z := dnorm_two_mul_le α
    set a : ℕ → ℝ := fun j => |Real.cos (Real.pi * (α + 2 ^ j * θ))| with ha
    have hfac : ∀ j ∈ range k, ‖1 + ee (α + 2 ^ j * θ)‖ = 2 * a j := by
      intro j _
      have := norm_ee_add_ee 0 (α + 2 ^ j * θ)
      rw [ee_zero, sub_zero] at this
      exact this
    rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range]
    have hpair : ∀ j, a j ≤ B ∨ a (j + 1) ≤ B := by
      intro j
      have hp := good_of_pair (a := α) (x := α + 2 ^ j * θ) (y := α + 2 ^ (j + 1) * θ)
        (by rw [pow_succ]; ring)
      have hcz : Real.cos (Real.pi * (z / 3)) ≤ B := by
        have := one_sub_cos_ge hz0 hz1
        rw [hB]; nlinarith
      rcases hp with h | h
      · left
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
      · right
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
    have hprod := prod_pairs_le a (fun _ => abs_nonneg _) (fun _ => Real.abs_cos_le_one _) hB0
      hpair k
    have hexp : lam / 4 - 1 ≤ Q' / 4 + k / 2 := by omega
    calc ‖∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))‖ * ((2 : ℝ) ^ k * ∏ j ∈ range k, a j)
        ≤ (2 ^ Q' * B ^ (Q' / 4)) * (2 ^ k * B ^ (k / 2)) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left hprod (by positivity))
            (mul_nonneg (by positivity) (prod_nonneg (fun _ _ => abs_nonneg _))) (by positivity)
      _ = 2 ^ lam * B ^ (Q' / 4 + k / 2) := by
          rw [show lam = Q' + k by omega, pow_add, pow_add]; ring
      _ ≤ 2 ^ lam * B ^ (lam / 4 - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hB0 hB1 hexp) (by positivity)

end DigitSums

#print axioms DigitSums.lemmaA2
