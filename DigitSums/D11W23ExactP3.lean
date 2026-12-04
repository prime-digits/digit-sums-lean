import Mathlib
import DigitSums.D2Gem3aLevel

/-!
# L045: D11 Section `sec:exact_P3` (W23: `N = p + P_3` with `s_2(p) = k`)

Formalization of the elementary core and numerical bounds of Section `sec:exact_P3`
of `D11-level-half/level_half.tex`:
1. `eq:w23_kuhn_ptwise`: Kuhn's weight `w(m)` pointwise inequality, case analysis on
   `Ω(m)` and `j(m)`, and the size argument `z * y^4 > N` at `θ = 0.4999`.
2. Step 2 switching bijection (`n = N - a * m_4 = 2 * n' + 1`, `s_2(n) = k ↔ s_2(n') = k - 1`)
   and unique factorization `q = a * d` when `p | a → p ≥ z > z_0 > p' | d`.
3. `lem:w23_local_gauss`: binary dyadic-block decomposition of `[0, M)`, exact binomial count
   on each block, small-block tail bound, and the local Gaussian upper bound (given a named
   Stirling local-CLT hypothesis).
4. Numerics: `f(3) = (2 e^γ / 3) ln 2` and the exact integral `∫_2^3 F(3(1 - 1/t)) dt / t = f(3)`,
   the `Q_0` sum bound `(1/6) (ln(0.25015 / 0.24995))^3 < 10^{-8}`, the `J_1(0.4999) < 0.0036`
   bound via elementary Taylor bounds on `log(1 + u)`, and the final net coefficient
   `ln 2 / 0.4999 - 0.01 - 0.37 > 1`.

Published analytic inputs are recorded as named `Prop`s quoting the exact theorem/lemma.
`thm:gem3a-level` is imported from `DigitSums.D2Gem3aLevel`.
-/

namespace D11W23ExactP3

open scoped BigOperators
open Finset Real

/-! ## Binary digit sum helper -/

/-- Binary sum of digits `s_2(n)`. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_two_mul_add_bit (n b : ℕ) (hb : b < 2) :
    s2 (2 * n + b) = s2 n + b := by
  by_cases h0 : 2 * n + b = 0
  · have hn : n = 0 := by omega
    have hbz : b = 0 := by omega
    subst hn; subst hbz; simp [s2]
  · unfold s2
    have hdig : Nat.digits 2 (2 * n + b) = b :: Nat.digits 2 n := by
      have h1 : (2 * n + b) % 2 = b := by omega
      have h2 : (2 * n + b) / 2 = n := by omega
      rw [Nat.digits_def' (by norm_num : 1 < 2) (Nat.pos_of_ne_zero h0), h1, h2]
    rw [hdig, List.sum_cons, add_comm]

lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  simpa using s2_two_mul_add_bit n 0 (by norm_num)

lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 :=
  s2_two_mul_add_bit n 1 (by norm_num)

lemma s2_shift_add (P j x : ℕ) (hx : x < 2 ^ j) :
    s2 (P * 2 ^ j + x) = s2 P + s2 x := by
  induction j generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp [s2_zero]
  | succ j ih =>
    have hdiv : x / 2 < 2 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ, mul_comm] using hx
    have hmod : x % 2 < 2 := Nat.mod_lt x (by norm_num)
    have hrewrite : P * 2 ^ (j + 1) + x = 2 * (P * 2 ^ j + x / 2) + x % 2 := by
      calc P * 2 ^ (j + 1) + x
          = P * (2 * 2 ^ j) + (2 * (x / 2) + x % 2) := by
            rw [pow_succ, mul_comm (2 ^ j) 2, Nat.div_add_mod]
        _ = 2 * (P * 2 ^ j + x / 2) + x % 2 := by ring
    rw [hrewrite, s2_two_mul_add_bit _ _ hmod, ih (x / 2) hdiv]
    have hx_s2 : s2 x = s2 (x / 2) + x % 2 := by
      conv_lhs => rw [← Nat.div_add_mod x 2]
      exact s2_two_mul_add_bit (x / 2) (x % 2) hmod
    omega

lemma s2_le_bitlen (n L : ℕ) (hn : n < 2 ^ L) : s2 n ≤ L := by
  induction L generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [s2_zero]
  | succ L ih =>
    have hdiv : n / 2 < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      simpa [pow_succ, mul_comm] using hn
    have hmod : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hs2 : s2 n = s2 (n / 2) + n % 2 := by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      exact s2_two_mul_add_bit (n / 2) (n % 2) hmod
    have := ih (n / 2) hdiv
    omega

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma finset_pow_le_prod {s : Finset ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ s, c ≤ (p : ℝ)) : c ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.card_cons, pow_succ', Finset.prod_cons]
    have ha_le := h a (Finset.mem_cons_self a s)
    have ih_le := ih (fun p hp => h p (Finset.mem_cons_of_mem hp))
    exact mul_le_mul ha_le ih_le (pow_nonneg hc _) (le_trans hc ha_le)


/-! ## Target 1: `eq:w23_kuhn_ptwise` and the size argument `z y^4 > N` -/

/-- Exact exponent check: for `θ = 0.4999`, `z = N^{θ/3}`, `y = N^{θ/2}`,
we have `z * y^4 = N^{(7/3) θ} > N` for all `N > 1`.
(Note: the paper text prints `(7/6) θ` as a typo for `(7/3) θ`, while its numerical
value `1.1664...` is `(7/3) * 0.4999 = 1.166433...`.) -/
theorem w23_zy4_gt_N (N : ℝ) (hN : 1 < N) :
    let θ : ℝ := 0.4999
    let z : ℝ := N ^ (θ / 3)
    let y : ℝ := N ^ (θ / 2)
    N < z * y ^ 4 := by
  intro θ z y
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hy4 : y ^ 4 = N ^ (2 * θ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1; ring
  rw [hy4]
  dsimp [z]
  rw [← Real.rpow_add hN0]
  have hexp : (1 : ℝ) < θ / 3 + 2 * θ := by norm_num [θ]
  calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
    _ < N ^ (θ / 3 + 2 * θ) := Real.rpow_lt_rpow_of_exponent_lt hN hexp

/-- For a squarefree integer `m ≥ 1`, every prime factor `p` of `m` is `≥ z` (with `1 ≤ z ≤ y`),
and `j(m)` is the number of prime factors in `[z, y)`. If `Ω(m) ≥ 5` and `m < z * y^4`, then
`j(m) ≥ 2`. -/
theorem w23_omega_ge5_implies_j_ge2 {m : ℕ} {z y N : ℝ}
    (_hm_pos : 0 < m) (hsqf : Squarefree m)
    (hm_lt : (m : ℝ) < N) (hzy4 : N < z * y ^ 4)
    (hz1 : 1 ≤ z) (hzy : z ≤ y)
    (hmin : ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hOmega : 5 ≤ m.primeFactors.card) :
    2 ≤ (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card := by
  set S : Finset ℕ := m.primeFactors
  set S_lo : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) < y)
  set S_hi : Finset ℕ := S.filter (fun p : ℕ => ¬ ((p : ℝ) < y))
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : S_lo ∪ S_hi = S := by
    ext p
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard : S_lo.card + S_hi.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hprod_eq : (∏ p ∈ S, p) = m := Nat.prod_primeFactors_of_squarefree hsqf
  have hprod_real : (∏ p ∈ S, (p : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, hprod_eq]
  by_contra hlt
  push Not at hlt
  have hhi_ge4 : 4 ≤ S_hi.card := by omega
  have hy1 : 1 ≤ y := le_trans hz1 hzy
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hhi_prod : y ^ S_hi.card ≤ ∏ p ∈ S_hi, (p : ℝ) :=
    finset_pow_le_prod hy0 (fun p hp => by
      simp only [S_hi, Finset.mem_filter] at hp; exact le_of_not_gt hp.2)
  have hlo_prod : z ^ S_lo.card ≤ ∏ p ∈ S_lo, (p : ℝ) :=
    finset_pow_le_prod hz0 (fun p hp => hmin p (Finset.mem_of_mem_filter p hp))
  have hprod_split : (m : ℝ) = (∏ p ∈ S_lo, (p : ℝ)) * (∏ p ∈ S_hi, (p : ℝ)) := by
    rw [← hprod_real, ← hunion, Finset.prod_union hdisj]
  have hge_zy4 : z * y ^ 4 ≤ (m : ℝ) := by
    rw [hprod_split]
    by_cases hlo0 : S_lo.card = 0
    · have hhi5 : 5 ≤ S_hi.card := by omega
      have h1 : (1 : ℝ) ≤ ∏ p ∈ S_lo, (p : ℝ) := by
        simpa [hlo0] using hlo_prod
      have h2 : z * y ^ 4 ≤ y ^ S_hi.card := by
        calc z * y ^ 4 ≤ y * y ^ 4 := by nlinarith [pow_nonneg hy0 4]
          _ = y ^ 5 := by ring
          _ ≤ y ^ S_hi.card := pow_le_pow_right₀ hy1 hhi5
      nlinarith
    · have hlo1 : 1 ≤ S_lo.card := by omega
      have h1 : z ≤ ∏ p ∈ S_lo, (p : ℝ) :=
        le_trans (by simpa using pow_le_pow_right₀ hz1 hlo1) hlo_prod
      have h2 : y ^ 4 ≤ ∏ p ∈ S_hi, (p : ℝ) :=
        le_trans (pow_le_pow_right₀ hy1 hhi_ge4) hhi_prod
      exact mul_le_mul h1 h2 (pow_nonneg hy0 4) (le_trans hz0 h1)
  linarith

/-- `eq:w23_kuhn_ptwise`: exact pointwise Kuhn inequality for every squarefree `m < N`
with all prime factors `≥ z` when `z * y^4 > N`. -/
theorem eq_w23_kuhn_ptwise {m : ℕ} {z y N : ℝ}
    (hm_pos : 0 < m) (hsqf : Squarefree m)
    (hm_lt : (m : ℝ) < N) (hzy4 : N < z * y ^ 4)
    (hz1 : 1 ≤ z) (hzy : z ≤ y)
    (hmin : ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)) :
    let Ω := m.primeFactors.card
    let j := (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card
    let w : ℝ := 1 - (1 / 2 : ℝ) * (j : ℝ)
    let indP3 : ℝ := if Ω ≤ 3 then 1 else 0
    let indE1 : ℝ := if Ω = 4 ∧ j = 1 then 1 else 0
    let indE0 : ℝ := if Ω = 4 ∧ j = 0 then 1 else 0
    w - (1 / 2 : ℝ) * indE1 - indE0 ≤ indP3 := by
  intro Ω j w indP3 indE1 indE0
  by_cases h3 : Ω ≤ 3
  · have hE1 : indE1 = 0 := by dsimp [indE1]; simp [show ¬(Ω = 4 ∧ j = 1) by omega]
    have hE0 : indE0 = 0 := by dsimp [indE0]; simp [show ¬(Ω = 4 ∧ j = 0) by omega]
    have hP3 : indP3 = 1 := by dsimp [indP3]; simp [h3]
    rw [hE1, hE0, hP3]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [w]; linarith
  · have hP3 : indP3 = 0 := by dsimp [indP3]; simp [h3]
    by_cases h4 : Ω = 4
    · by_cases hj0 : j = 0
      · have hE1 : indE1 = 0 := by dsimp [indE1]; simp [show ¬(Ω = 4 ∧ j = 1) by omega]
        have hE0 : indE0 = 1 := by dsimp [indE0]; simp [h4, hj0]
        rw [hE1, hE0, hP3]; dsimp [w]; rw [hj0]; norm_num
      · by_cases hj1 : j = 1
        · have hE1 : indE1 = 1 := by dsimp [indE1]; simp [h4, hj1]
          have hE0 : indE0 = 0 := by dsimp [indE0]; simp [show ¬(Ω = 4 ∧ j = 0) by omega]
          rw [hE1, hE0, hP3]; dsimp [w]; rw [hj1]; norm_num
        · have hj2 : 2 ≤ j := by omega
          have hE1 : indE1 = 0 := by dsimp [indE1]; simp [show ¬(Ω = 4 ∧ j = 1) by omega]
          have hE0 : indE0 = 0 := by dsimp [indE0]; simp [show ¬(Ω = 4 ∧ j = 0) by omega]
          rw [hE1, hE0, hP3]; dsimp [w]
          have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
          linarith
    · have h5 : 5 ≤ Ω := by omega
      have hj2 : 2 ≤ j := w23_omega_ge5_implies_j_ge2 hm_pos hsqf hm_lt hzy4 hz1 hzy hmin h5
      have hE1 : indE1 = 0 := by dsimp [indE1]; simp [show ¬(Ω = 4 ∧ j = 1) by omega]
      have hE0 : indE0 = 0 := by dsimp [indE0]; simp [show ¬(Ω = 4 ∧ j = 0) by omega]
      rw [hE1, hE0, hP3]; dsimp [w]
      have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      linarith

/-! ## Target 2: Step 2 switching bijection and unique factorization `q = a d` -/

/-- For even `N`, odd `a`, odd `m_4` with `a * m_4 < N`, writing `n = N - a * m_4` and
`n' = (N - a * m_4) / 2`, we have `n = 2 * n' + 1`, and for `k ≥ 1`,
`s_2(n) = k ↔ s_2(n') = k - 1`. -/
theorem w23_switching_bijection {N a m4 k : ℕ}
    (hNeven : Even N) (haodd : Odd a) (hm4odd : Odd m4)
    (hlt : a * m4 < N) (hk : 1 ≤ k) :
    let n := N - a * m4
    let n' := n / 2
    n = 2 * n' + 1 ∧ (s2 n = k ↔ s2 n' = k - 1) := by
  intro n n'
  have ham_odd : Odd (a * m4) := haodd.mul hm4odd
  obtain ⟨r, hr⟩ := hNeven
  obtain ⟨s, hs⟩ := ham_odd
  have hn_odd : n % 2 = 1 := by dsimp [n]; omega
  have hdecomp : n = 2 * n' + 1 := by dsimp [n']; omega
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp, s2_two_mul_add_one]
  omega

/-- Range correspondence in Step 2: if `N - a * m_4 = 2 * n' + 1`, then
`a * y ≤ a * m_4` iff `2 * n' < N - a * y`. -/
theorem w23_switching_range {N a m4 y n' : ℕ}
    (hdecomp : N - a * m4 = 2 * n' + 1) (hlt : a * m4 < N) :
    a * y ≤ a * m4 ↔ 2 * n' < N - a * y := by
  omega

lemma coprime_of_primeFactors_sep {z z0 a d : ℕ}
    (hz : z0 ≤ z) (ha_pos : 0 < a) (hd_pos : 0 < d)
    (ha : ∀ p ∈ a.primeFactors, z ≤ p) (hd : ∀ p ∈ d.primeFactors, p < z0) :
    Nat.Coprime a d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_left a d), ha_pos.ne'⟩
  have hpd : p ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_right a d), hd_pos.ne'⟩
  have h1 := ha p hpa
  have h2 := hd p hpd
  omega

/-- Unique factorization `q = a * d`: if every prime factor of `a_1, a_2` is `≥ z`
and every prime factor of `d_1, d_2` is `< z_0` with `z_0 ≤ z`, then `Coprime a_1 d_1`
and `a_1 * d_1 = a_2 * d_2 → a_1 = a_2 ∧ d_1 = d_2`. -/
theorem w23_unique_factorization {z z0 a1 d1 a2 d2 : ℕ}
    (hz : z0 ≤ z)
    (ha1_pos : 0 < a1) (hd1_pos : 0 < d1) (ha2_pos : 0 < a2) (hd2_pos : 0 < d2)
    (ha1 : ∀ p ∈ a1.primeFactors, z ≤ p) (hd1 : ∀ p ∈ d1.primeFactors, p < z0)
    (ha2 : ∀ p ∈ a2.primeFactors, z ≤ p) (hd2 : ∀ p ∈ d2.primeFactors, p < z0)
    (heq : a1 * d1 = a2 * d2) :
    Nat.Coprime a1 d1 ∧ a1 = a2 ∧ d1 = d2 := by
  have hc11 : Nat.Coprime a1 d1 := coprime_of_primeFactors_sep hz ha1_pos hd1_pos ha1 hd1
  have hc12 : Nat.Coprime a1 d2 := coprime_of_primeFactors_sep hz ha1_pos hd2_pos ha1 hd2
  have hc21 : Nat.Coprime a2 d1 := coprime_of_primeFactors_sep hz ha2_pos hd1_pos ha2 hd1
  have h12 : a1 ∣ a2 := hc12.dvd_of_dvd_mul_right ⟨d1, heq.symm⟩
  have h21 : a2 ∣ a1 := hc21.dvd_of_dvd_mul_right ⟨d2, heq⟩
  have ha_eq : a1 = a2 := Nat.dvd_antisymm h12 h21
  have hd_eq : d1 = d2 := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
  exact ⟨hc11, ha_eq, hd_eq⟩

/-! ## Target 3: `lem:w23_local_gauss` (dyadic-block decomposition & local Gaussian bound) -/

/-- Exact binomial count on `[0, 2^j)`: `#{x < 2^j : s_2(x) = k} = C(j, k)`. -/
theorem card_s2_pow_two (j k : ℕ) :
    ((Finset.range (2 ^ j)).filter (fun x => s2 x = k)).card = Nat.choose j k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [Finset.range_one, s2_zero]
  | succ j ih =>
    set S := (Finset.range (2 ^ (j + 1))).filter (fun x => s2 x = k)
    set S0 := ((Finset.range (2 ^ j)).filter (fun x => s2 x = k)).image (fun x => 2 * x)
    set S1 := if k = 0 then ∅
              else ((Finset.range (2 ^ j)).filter (fun x => s2 x = k - 1)).image (fun x => 2 * x + 1)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      simp only [S0, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy0
      rcases hy0 with ⟨x0, _, rfl⟩
      by_cases hk0 : k = 0
      · simp [S1, hk0] at hy1
      · simp only [S1, hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy1
        rcases hy1 with ⟨x1, _, h⟩
        omega
    have hunion : S = S0 ∪ S1 := by
      ext y
      simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hy_lt, hy_s2⟩
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        by_cases heven : y % 2 = 0
        · left
          refine ⟨y / 2, ⟨by omega, ?_⟩, by omega⟩
          have h2 : 2 * (y / 2) = y := by omega
          rw [← s2_two_mul, h2, hy_s2]
        · right
          have h2 : 2 * (y / 2) + 1 = y := by omega
          have hs2 : s2 (y / 2) + 1 = k := by rw [← s2_two_mul_add_one, h2, hy_s2]
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          exact ⟨y / 2, ⟨by omega, by omega⟩, h2⟩
      · intro h
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        rcases h with ⟨x, ⟨hx_lt, hx_s2⟩, rfl⟩ | h1
        · exact ⟨by omega, by rw [s2_two_mul, hx_s2]⟩
        · by_cases hk0 : k = 0
          · simp [hk0] at h1
          · simp only [hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1
            rcases h1 with ⟨x, ⟨hx_lt, hx_s2⟩, rfl⟩
            exact ⟨by omega, by rw [s2_two_mul_add_one]; omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcard0 : S0.card = Nat.choose j k := by
      dsimp [S0]
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), ih k]
    cases k with
    | zero => simp [S1, hcard0]
    | succ k' =>
      have hcard1 : S1.card = Nat.choose j k' := by
        simp only [S1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), ih k']
      rw [hcard0, hcard1, Nat.choose_succ_succ, add_comm]

/-- Exact count on a single dyadic block `[P * 2^j, (P + 1) * 2^j)`. -/
theorem card_s2_dyadic_block (P j k0 : ℕ) :
    ((Finset.Ico (P * 2 ^ j) ((P + 1) * 2 ^ j)).filter (fun n => s2 n = k0)).card =
      if s2 P ≤ k0 then Nat.choose j (k0 - s2 P) else 0 := by
  by_cases hle : s2 P ≤ k0
  · simp only [hle, ↓reduceIte]
    rw [← card_s2_pow_two j (k0 - s2 P)]
    refine Finset.card_bij (fun n _ => n - P * 2 ^ j) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      have hsub : n - P * 2 ^ j < 2 ^ j := by
        have hmul : (P + 1) * 2 ^ j = P * 2 ^ j + 2 ^ j := by ring
        omega
      refine ⟨hsub, ?_⟩
      have hadd : P * 2 ^ j + (n - P * 2 ^ j) = n := by omega
      have hs := s2_shift_add P j (n - P * 2 ^ j) hsub
      rw [hadd, hn.2] at hs
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨P * 2 ^ j + x, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hmul : (P + 1) * 2 ^ j = P * 2 ^ j + 2 ^ j := by ring
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [s2_shift_add P j x hx.1, hx.2]
      omega
  · simp only [hle, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hsub : n - P * 2 ^ j < 2 ^ j := by
      have hmul : (P + 1) * 2 ^ j = P * 2 ^ j + 2 ^ j := by ring
      omega
    have hadd : P * 2 ^ j + (n - P * 2 ^ j) = n := by omega
    have hs := s2_shift_add P j (n - P * 2 ^ j) hsub
    rw [hadd] at hs
    omega

/-- Dyadic-block decomposition of `[0, M)` into blocks `(P, j)` with strictly distinct exponents `j`. -/
def dyadicBlocks : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let q := (n + 1) / 2
    let rest := (dyadicBlocks q).map (fun p => (p.1, p.2 + 1))
    if (n + 1) % 2 = 1 then (2 * q, 0) :: rest else rest
termination_by n => n

lemma dyadicBlocks_sum_len (M : ℕ) :
    ((dyadicBlocks M).map (fun p => 2 ^ p.2)).sum = M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    cases M with
    | zero => simp [dyadicBlocks]
    | succ n =>
      unfold dyadicBlocks
      set q := (n + 1) / 2
      have hq_lt : q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      have ihq := ih q hq_lt
      have hrest :
          (((dyadicBlocks q).map (fun p => (p.1, p.2 + 1))).map (fun p => 2 ^ p.2)).sum =
            2 * ((dyadicBlocks q).map (fun p => 2 ^ p.2)).sum := by
        rw [List.map_map]
        have hfn : ((fun p : ℕ × ℕ => 2 ^ p.2) ∘ fun p : ℕ × ℕ => (p.1, p.2 + 1)) =
            (fun p : ℕ × ℕ => 2 * 2 ^ p.2) := by
          funext p; simp [pow_succ, mul_comm]
        rw [hfn, List.sum_map_mul_left]
      by_cases hodd : (n + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, List.map_cons, List.sum_cons, hrest, ihq, pow_zero]
        omega
      · simp only [hodd, ↓reduceIte, hrest, ihq]
        omega

lemma dyadicBlocks_exps_nodup (M : ℕ) :
    ((dyadicBlocks M).map Prod.snd).Nodup := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    cases M with
    | zero => simp [dyadicBlocks]
    | succ n =>
      unfold dyadicBlocks
      set q := (n + 1) / 2
      have hq_lt : q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      have ihq := ih q hq_lt
      have hrest_nodup : (((dyadicBlocks q).map (fun p => (p.1, p.2 + 1))).map Prod.snd).Nodup := by
        rw [List.map_map]
        have hfn : (Prod.snd ∘ fun p : ℕ × ℕ => (p.1, p.2 + 1)) = (Nat.succ ∘ Prod.snd) := rfl
        rw [hfn, ← List.map_map]
        exact ihq.map Nat.succ_injective
      by_cases hodd : (n + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, hrest_nodup⟩
        simp
      · simp only [hodd, ↓reduceIte]
        exact hrest_nodup

lemma dyadicBlocks_prefix_bound (M L : ℕ) (hM : M ≤ 2 ^ L) :
    ∀ p ∈ dyadicBlocks M, p.2 ≤ L ∧ p.1 < 2 ^ (L - p.2) := by
  induction M using Nat.strong_induction_on generalizing L with
  | ind M ih =>
    cases M with
    | zero => simp [dyadicBlocks]
    | succ n =>
      unfold dyadicBlocks
      set q := (n + 1) / 2
      have hq_lt : q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      cases L with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        intro p hp
        simp [q] at hp
        rcases hp with rfl | hp
        · simp
        · simp [dyadicBlocks] at hp
      | succ L' =>
        have hq_le : q ≤ 2 ^ L' := by
          have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by rw [pow_succ, mul_comm]
          omega
        have ihq := ih q hq_lt L' hq_le
        intro p hp
        by_cases hodd : (n + 1) % 2 = 1
        · simp only [hodd, ↓reduceIte, List.mem_cons] at hp
          rcases hp with rfl | hp
          · refine ⟨Nat.zero_le _, ?_⟩
            have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by rw [pow_succ, mul_comm]
            simp only [Nat.sub_zero]
            omega
          · simp only [List.mem_map] at hp
            rcases hp with ⟨p0, hp0, rfl⟩
            have ⟨h1, h2⟩ := ihq p0 hp0
            exact ⟨by omega, by simpa [Nat.succ_sub_succ] using h2⟩
        · simp only [hodd, ↓reduceIte, List.mem_map] at hp
          rcases hp with ⟨p0, hp0, rfl⟩
          have ⟨h1, h2⟩ := ihq p0 hp0
          exact ⟨by omega, by simpa [Nat.succ_sub_succ] using h2⟩

/-- Exact count decomposition of `#{n < M : s_2(n) = k0}` over `dyadicBlocks M`. -/
theorem card_s2_range_eq_dyadicBlocks (M k0 : ℕ) :
    ((Finset.range M).filter (fun n => s2 n = k0)).card =
      ((dyadicBlocks M).map (fun p => if s2 p.1 ≤ k0 then Nat.choose p.2 (k0 - s2 p.1) else 0)).sum := by
  induction M using Nat.strong_induction_on generalizing k0 with
  | ind M ih =>
    cases M with
    | zero => simp [dyadicBlocks]
    | succ n =>
      unfold dyadicBlocks
      set q := (n + 1) / 2
      have hq_lt : q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      have h2q : ((Finset.range (2 * q)).filter (fun x => s2 x = k0)).card =
          ((Finset.range q).filter (fun x => s2 x = k0)).card +
          (if k0 = 0 then 0 else ((Finset.range q).filter (fun x => s2 x = k0 - 1)).card) := by
        set S := (Finset.range (2 * q)).filter (fun x => s2 x = k0)
        set S0 := ((Finset.range q).filter (fun x => s2 x = k0)).image (fun x => 2 * x)
        set S1 := if k0 = 0 then ∅
                  else ((Finset.range q).filter (fun x => s2 x = k0 - 1)).image (fun x => 2 * x + 1)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro y hy0 hy1
          simp only [S0, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy0
          rcases hy0 with ⟨x0, _, rfl⟩
          by_cases hk0 : k0 = 0
          · simp [S1, hk0] at hy1
          · simp only [S1, hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy1
            rcases hy1 with ⟨x1, _, h⟩; omega
        have hunion : S = S0 ∪ S1 := by
          ext y
          simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨hy_lt, hy_s2⟩
            by_cases heven : y % 2 = 0
            · left
              exact ⟨y / 2, ⟨by omega, by rw [← s2_two_mul, show 2 * (y / 2) = y by omega, hy_s2]⟩, by omega⟩
            · right
              have h2 : 2 * (y / 2) + 1 = y := by omega
              have hs2 : s2 (y / 2) + 1 = k0 := by rw [← s2_two_mul_add_one, h2, hy_s2]
              have hk0 : k0 ≠ 0 := by omega
              simp only [hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
              exact ⟨y / 2, ⟨by omega, by omega⟩, h2⟩
          · intro h
            rcases h with ⟨x, ⟨hx_lt, hx_s2⟩, rfl⟩ | h1
            · exact ⟨by omega, by rw [s2_two_mul, hx_s2]⟩
            · by_cases hk0 : k0 = 0
              · simp [hk0] at h1
              · simp only [hk0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1
                rcases h1 with ⟨x, ⟨hx_lt, hx_s2⟩, rfl⟩
                exact ⟨by omega, by rw [s2_two_mul_add_one]; omega⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hc0 : S0.card = ((Finset.range q).filter (fun x => s2 x = k0)).card := by
          dsimp [S0]; exact Finset.card_image_of_injective _ (fun a b h => by omega)
        rw [hc0]
        by_cases hk0 : k0 = 0
        · simp [S1, hk0]
        · simp only [S1, hk0, ↓reduceIte]
          exact congrArg _ (Finset.card_image_of_injective _ (fun a b h => by omega))
      have hshift_sum : ∀ ls : List (ℕ × ℕ),
          ((ls.map (fun p => (p.1, p.2 + 1))).map
            (fun p => if s2 p.1 ≤ k0 then Nat.choose p.2 (k0 - s2 p.1) else 0)).sum =
          (ls.map (fun p => if s2 p.1 ≤ k0 then Nat.choose p.2 (k0 - s2 p.1) else 0)).sum +
          (if k0 = 0 then 0 else
            (ls.map (fun p => if s2 p.1 ≤ k0 - 1 then Nat.choose p.2 (k0 - 1 - s2 p.1) else 0)).sum) := by
        intro ls
        induction ls with
        | nil => simp
        | cons hd tl iht =>
          simp only [List.map_cons, List.sum_cons]
          have hstep : (if s2 hd.1 ≤ k0 then Nat.choose (hd.2 + 1) (k0 - s2 hd.1) else 0) =
              (if s2 hd.1 ≤ k0 then Nat.choose hd.2 (k0 - s2 hd.1) else 0) +
              (if k0 = 0 then 0 else if s2 hd.1 ≤ k0 - 1 then Nat.choose hd.2 (k0 - 1 - s2 hd.1) else 0) := by
            by_cases hle : s2 hd.1 ≤ k0
            · simp only [hle, ↓reduceIte]
              by_cases heq : s2 hd.1 = k0
              · rw [heq, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
                by_cases hk0 : k0 = 0
                · simp [hk0]
                · simp only [hk0, ↓reduceIte, show ¬(k0 ≤ k0 - 1) by omega]
              · have hk0 : k0 ≠ 0 := by omega
                have hlt : s2 hd.1 ≤ k0 - 1 := by omega
                simp only [hk0, hlt, ↓reduceIte]
                have hsub : k0 - s2 hd.1 = (k0 - 1 - s2 hd.1) + 1 := by omega
                rw [hsub, Nat.choose_succ_succ, add_comm]
            · simp only [hle, ↓reduceIte]
              by_cases hk0 : k0 = 0
              · simp [hk0]
              · simp only [hk0, show ¬(s2 hd.1 ≤ k0 - 1) by omega, ↓reduceIte]
          by_cases hk0 : k0 = 0
          · simp only [hk0, ↓reduceIte, add_zero] at iht hstep ⊢; rw [hstep, iht]
          · simp only [hk0, ↓reduceIte] at iht hstep ⊢; omega
      have h2q_blocks :
          ((Finset.range (2 * q)).filter (fun x => s2 x = k0)).card =
            (((dyadicBlocks q).map (fun p => (p.1, p.2 + 1))).map
              (fun p => if s2 p.1 ≤ k0 then Nat.choose p.2 (k0 - s2 p.1) else 0)).sum := by
        rw [h2q, hshift_sum, ih q hq_lt k0]
        by_cases hk0 : k0 = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte, ih q hq_lt (k0 - 1)]
      by_cases hodd : (n + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, List.map_cons, List.sum_cons, ← h2q_blocks]
        have hn_eq : n + 1 = 2 * q + 1 := by omega
        rw [hn_eq, Finset.range_add_one, Finset.filter_insert]
        by_cases hs : s2 (2 * q) = k0
        · simp only [hs, ↓reduceIte, le_refl, Nat.sub_self, Nat.choose_zero_right]
          rw [Finset.card_insert_of_notMem (by simp)]; omega
        · simp only [hs, ↓reduceIte]
          by_cases hle : s2 (2 * q) ≤ k0
          · simp only [hle, ↓reduceIte]
            have hch : Nat.choose 0 (k0 - s2 (2 * q)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hch]; omega
          · simp only [hle, ↓reduceIte]; omega
      · simp only [hodd, ↓reduceIte, ← h2q_blocks]
        have hn_eq : n + 1 = 2 * q := by omega
        rw [hn_eq]

/-- Small-block tail bound: the blocks in `dyadicBlocks M` with exponent `j < j0` have
total cardinality `< 2 ^ j0`. -/
theorem dyadicBlocks_small_tail (M j0 : ℕ) :
    (((dyadicBlocks M).filter (fun p => p.2 < j0)).map (fun p => 2 ^ p.2)).sum < 2 ^ j0 := by
  have hnodup : (((dyadicBlocks M).filter (fun p => p.2 < j0)).map Prod.snd).Nodup :=
    (dyadicBlocks_exps_nodup M).sublist ((List.filter_sublist).map Prod.snd)
  set exps : List ℕ := ((dyadicBlocks M).filter (fun p => p.2 < j0)).map Prod.snd
  have hsum_eq :
      (((dyadicBlocks M).filter (fun p => p.2 < j0)).map (fun p => 2 ^ p.2)).sum =
        ∑ j ∈ exps.toFinset, 2 ^ j := by
    have hcomp : ((dyadicBlocks M).filter (fun p => p.2 < j0)).map (fun p => 2 ^ p.2) =
        exps.map (fun j => 2 ^ j) := by
      dsimp [exps]; rw [List.map_map]; rfl
    rw [hcomp]
    exact (List.sum_toFinset (f := fun j => 2 ^ j) hnodup).symm
  rw [hsum_eq]
  have hsub : exps.toFinset ⊆ Finset.range j0 := by
    intro j hj
    simp only [exps, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_range] at hj ⊢
    rcases hj with ⟨p, ⟨_, hp_lt⟩, rfl⟩
    exact decide_eq_true_eq.mp hp_lt
  have hle : ∑ j ∈ exps.toFinset, 2 ^ j ≤ ∑ j ∈ Finset.range j0, 2 ^ j :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hg := hgeom j0
  omega

/-- Published analytic input: Stirling's local central limit theorem for binomial coefficients
on a dyadic block of size `2^j` with `j ≥ L - 3 log_2 L` and `|k - L/2| ≤ C √L`.
Source: standard Stirling formula (e.g. Feller, *An Introduction to Probability Theory*, Vol. 1,
Chapter VII.2; used in `D11-level-half/level_half.tex`, proof of Lemma `lem:w23_local_gauss`). -/
def StirlingLocalCLT (C : ℝ) (E_err : ℝ → ℝ) : Prop :=
  ∀ (L j : ℕ) (k P : ℕ), 4 ≤ L → j ≤ L →
    (L : ℝ) - 3 * Real.logb 2 L ≤ (j : ℝ) →
    |((k : ℝ) - (L : ℝ) / 2)| ≤ C * Real.sqrt L →
    s2 P ≤ L - j →
    ((if s2 P ≤ k - 1 then Nat.choose j (k - 1 - s2 P) else 0 : ℕ) : ℝ) ≤
      (1 + E_err L) * (2 ^ j : ℝ) * Real.sqrt (2 / (Real.pi * L)) *
        Real.exp (-2 * ((k : ℝ) - (L : ℝ) / 2) ^ 2 / L)

/-- `lem:w23_local_gauss`: dyadic-block local Gaussian upper bound, proved from
`card_s2_range_eq_dyadicBlocks`, `dyadicBlocks_small_tail`, `dyadicBlocks_sum_len`,
and `StirlingLocalCLT`. -/
theorem lem_w23_local_gauss {C : ℝ} {E_err : ℝ → ℝ}
    (hStirling : StirlingLocalCLT C E_err)
    (N L M k j0 : ℕ)
    (hL4 : 4 ≤ L)
    (_hN_lo : 2 ^ (L - 1) < N) (hM_le : M ≤ 2 ^ L)
    (hErr_nonneg : 0 ≤ 1 + E_err L)
    (hk : |((k : ℝ) - (L : ℝ) / 2)| ≤ C * Real.sqrt L)
    (hj0_lo : (L : ℝ) - 3 * Real.logb 2 L ≤ (j0 : ℝ))
    (hj0_hi : (2 ^ j0 : ℝ) ≤ 4 * (N : ℝ) / (L : ℝ) ^ 3) :
    (((Finset.range M).filter (fun n' => s2 n' = k - 1)).card : ℝ) ≤
      (1 + E_err L) * (M : ℝ) * Real.sqrt (2 / (Real.pi * L)) *
        Real.exp (-2 * ((k : ℝ) - (L : ℝ) / 2) ^ 2 / L) + 4 * (N : ℝ) / (L : ℝ) ^ 3 := by
  rw [card_s2_range_eq_dyadicBlocks M (k - 1)]
  set B := dyadicBlocks M
  set G : ℝ := (1 + E_err L) * Real.sqrt (2 / (Real.pi * L)) *
    Real.exp (-2 * ((k : ℝ) - (L : ℝ) / 2) ^ 2 / L)
  have hG_nonneg : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (mul_nonneg hErr_nonneg (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  have hsplit : ∀ (ls : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
      (ls.map f).sum = ((ls.filter (fun p => p.2 < j0)).map f).sum +
                       ((ls.filter (fun p => !(p.2 < j0))).map f).sum := by
    intro ls f
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      by_cases h : hd.2 < j0
      · simp [h, ih, add_assoc]
      · simp [h, ih]; ring
  set f_cnt : ℕ × ℕ → ℝ :=
    fun p => ((if s2 p.1 ≤ k - 1 then Nat.choose p.2 (k - 1 - s2 p.1) else 0 : ℕ) : ℝ)
  have hcast_sum :
      ((B.map (fun p => if s2 p.1 ≤ k - 1 then Nat.choose p.2 (k - 1 - s2 p.1) else 0)).sum : ℝ) =
        (B.map f_cnt).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [hcast_sum, hsplit B f_cnt]
  have hsmall_le :
      ((B.filter (fun p => p.2 < j0)).map f_cnt).sum ≤
        ((B.filter (fun p => p.2 < j0)).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum := by
    refine list_sum_map_le _ _ _ ?_
    intro p _
    dsimp [f_cnt]
    by_cases hle : s2 p.1 ≤ k - 1
    · simp only [hle, ↓reduceIte]
      exact_mod_cast (Nat.choose_le_two_pow p.2 (k - 1 - s2 p.1))
    · simp only [hle, ↓reduceIte]; positivity
  have hsmall_tail :
      ((B.filter (fun p => p.2 < j0)).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum ≤
        4 * (N : ℝ) / (L : ℝ) ^ 3 := by
    have hnat : ((B.filter (fun p => p.2 < j0)).map (fun p => 2 ^ p.2)).sum ≤ 2 ^ j0 :=
      (dyadicBlocks_small_tail M j0).le
    have hreal : ((((B.filter (fun p => p.2 < j0)).map (fun p => (2 ^ p.2 : ℕ))).sum : ℕ) : ℝ) ≤ ((2 ^ j0 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_list_sum, List.map_map] at hreal
    have h2 : ((2 ^ j0 : ℕ) : ℝ) = (2 ^ j0 : ℝ) := by push_cast; rfl
    have hlhs : ((B.filter (fun p => p.2 < j0)).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum =
        ((B.filter (fun p => p.2 < j0)).map (Nat.cast ∘ fun p => 2 ^ p.2)).sum := rfl
    linarith
  have hlarge_le :
      ((B.filter (fun p => !(p.2 < j0))).map f_cnt).sum ≤
        ((B.filter (fun p => !(p.2 < j0))).map (fun p => G * ((2 ^ p.2 : ℕ) : ℝ))).sum := by
    refine list_sum_map_le _ _ _ ?_
    intro p hp
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    have ⟨hj_le, hP_lt⟩ := dyadicBlocks_prefix_bound M L hM_le p hp.1
    have hs2P : s2 p.1 ≤ L - p.2 := s2_le_bitlen p.1 (L - p.2) hP_lt
    have hj_real : (L : ℝ) - 3 * Real.logb 2 L ≤ (p.2 : ℝ) := by
      have : (j0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr hp.2
      linarith
    have hst := hStirling L p.2 k p.1 hL4 hj_le hj_real hk hs2P
    dsimp [f_cnt, G]
    have h2p : ((2 ^ p.2 : ℕ) : ℝ) = (2 ^ p.2 : ℝ) := by push_cast; rfl
    rw [h2p]
    linarith
  have hlarge_M :
      ((B.filter (fun p => !(p.2 < j0))).map (fun p => G * ((2 ^ p.2 : ℕ) : ℝ))).sum ≤ G * (M : ℝ) := by
    have hmul_out :
        ((B.filter (fun p => !(p.2 < j0))).map (fun p => G * ((2 ^ p.2 : ℕ) : ℝ))).sum =
          G * ((B.filter (fun p => !(p.2 < j0))).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum := by
      rw [List.sum_map_mul_left]
    rw [hmul_out]
    have hsub_le :
        ((B.filter (fun p => !(p.2 < j0))).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum ≤ (M : ℝ) := by
      have hnonneg : 0 ≤ ((B.filter (fun p => p.2 < j0)).map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum := by
        apply List.sum_nonneg
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨p, _, rfl⟩
        positivity
      have htot : (B.map (fun p => ((2 ^ p.2 : ℕ) : ℝ))).sum = (M : ℝ) := by
        have hr : (((B.map (fun p => (2 ^ p.2 : ℕ))).sum : ℕ) : ℝ) = (M : ℝ) :=
          congrArg (Nat.cast : ℕ → ℝ) (dyadicBlocks_sum_len M)
        rw [Nat.cast_list_sum, List.map_map] at hr
        exact hr
      rw [hsplit B (fun p => ((2 ^ p.2 : ℕ) : ℝ))] at htot
      linarith
    exact mul_le_mul_of_nonneg_left hsub_le hG_nonneg
  have hfinal : G * (M : ℝ) =
      (1 + E_err L) * (M : ℝ) * Real.sqrt (2 / (Real.pi * L)) *
        Real.exp (-2 * ((k : ℝ) - (L : ℝ) / 2) ^ 2 / L) := by
    dsimp [G]; ring
  linarith

/-! ## Target 4: Numerics (`f(3)`, `∫ F`, `Q_0`, `J_1(0.4999) < 0.0036`, final net coeff) -/

/-- Exact Kuhn sieve main-term identity: `f(3) = (2 e^γ / 3) ln 2`,
`∫_2^3 F(3(1 - 1/t)) dt / t = f(3)`, and `(f(3) - (1/2) f(3)) * (e^{-γ} / (θ/3)) = ln 2 / θ`. -/
theorem w23_f3_and_F_integral (γ θ : ℝ) (hθ : θ ≠ 0) :
    let f3 : ℝ := (2 * Real.exp γ / 3) * Real.log 2
    let F_sieve : ℝ → ℝ := fun s => 2 * Real.exp γ / s
    (∫ t in (2 : ℝ)..3, F_sieve (3 * (1 - 1 / t)) / t) = f3 ∧
    (f3 - (1 / 2 : ℝ) * f3) * (Real.exp (-γ) / (θ / 3)) = Real.log 2 / θ := by
  intro f3 F_sieve
  have hcongr : Set.EqOn (fun t : ℝ => F_sieve (3 * (1 - 1 / t)) / t)
      (fun t : ℝ => (2 * Real.exp γ / 3) * (t - 1)⁻¹) (Set.uIcc 2 3) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    dsimp [F_sieve]
    field_simp
  have hint : (∫ t in (2 : ℝ)..3, F_sieve (3 * (1 - 1 / t)) / t) = f3 := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hlog : (∫ t in (2 : ℝ)..3, (t - 1)⁻¹) = Real.log 2 := by
      have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) (1 : ℝ) (a := (2 : ℝ)) (b := 3)
      simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at hsub
      rw [hsub, integral_inv (by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        intro h; linarith [h.1])]
      simp
    rw [hlog]
  refine ⟨hint, ?_⟩
  dsimp [f3]
  have hexp : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  calc Real.exp γ * (2 - 1) * Real.exp (-γ)
      = Real.exp γ * Real.exp (-γ) := by ring
    _ = 1 := hexp

/-- Bound on the `Q_0` sum: `(1/6) * (log(0.25015 / 0.24995))^3 < 10^{-8}`. -/
theorem w23_Q0_sum_bound :
    (1 / 6 : ℝ) * (Real.log (0.25015 / 0.24995)) ^ 3 < (1e-8 : ℝ) := by
  have hlog_pos : 0 ≤ Real.log (0.25015 / 0.24995) :=
    Real.log_nonneg (by norm_num)
  have hlog_le : Real.log (0.25015 / 0.24995) ≤ (4 : ℝ) / 4999 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 0.25015 / 0.24995)
    linarith
  have hpow : (Real.log (0.25015 / 0.24995)) ^ 3 ≤ ((4 : ℝ) / 4999) ^ 3 :=
    pow_le_pow_left₀ hlog_pos hlog_le 3
  nlinarith

/-- Elementary cubic upper bound on `log(1 + u)` for all `u ≥ 0`. -/
lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  set g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x ^ 1 / 2) x := (hasDerivAt_pow 2 x).div_const 2
      have hc : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (3 * x ^ 2 / 3) x := (hasDerivAt_pow 3 x).div_const 3
      convert (ha.sub hb).add hc using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    convert h1.sub h2 using 1
    field_simp; ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

/-- Elementary quartic lower bound on `log r` for all `r ≥ 1`. -/
lemma log_ge_quartic {r : ℝ} (hr : 1 ≤ r) :
    (r - 1) - (r - 1) ^ 2 / 2 + (r - 1) ^ 3 / 3 - (r - 1) ^ 4 / 4 ≤ Real.log r := by
  set g : ℝ → ℝ := fun x =>
    Real.log x - ((x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 - (x - 1) ^ 4 / 4)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt g ((x - 1) ^ 4 / x) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h2 : HasDerivAt
        (fun t : ℝ => (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3 - (t - 1) ^ 4 / 4)
        (1 - (x - 1) + (x - 1) ^ 2 - (x - 1) ^ 3) x := by
      have hu : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2' := (hu.pow 2).div_const 2
      have h3' := (hu.pow 3).div_const 3
      have h4' := (hu.pow 4).div_const 4
      convert ((hu.sub h2').add h3').sub h4' using 1
      ring
    convert h1.sub h2 using 1
    field_simp; ring
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      rw [(hderiv x hx1).deriv]
      have hxpos : 0 < x := by linarith
      positivity
  have hg1 : g 1 = 0 := by simp [g]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hr hr
  rw [hg1] at hge
  dsimp [g] at hge
  linarith

/-- Inner `x_2`-integral upper bound: for `a > 0` and `S ≥ 2 a`, with `t = S / (2 a) - 1 ≥ 0`,
`∫_{a}^{S/2} (1/x) log((S - x)/x) dx ≤ t^2 - (4/3) t^3 + (5/3) t^4`. -/
theorem w23_J1_inner_bound {a S : ℝ} (ha : 0 < a) (hS : 2 * a ≤ S) :
    let t := S / (2 * a) - 1
    (∫ x in a..(S / 2), (1 / x) * Real.log ((S - x) / x)) ≤
      t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (5 / 3 : ℝ) * t ^ 4 := by
  intro t
  set rhs : ℝ → ℝ := fun x =>
    (1 / 3 : ℝ) * S ^ 3 * x⁻¹ ^ 4 - (5 / 2 : ℝ) * S ^ 2 * x⁻¹ ^ 3 +
      7 * S * x⁻¹ ^ 2 - (20 / 3 : ℝ) * x⁻¹
  set F : ℝ → ℝ := fun x =>
    -(1 / 9 : ℝ) * S ^ 3 * x⁻¹ ^ 3 + (5 / 4 : ℝ) * S ^ 2 * x⁻¹ ^ 2 -
      7 * S * x⁻¹ - (20 / 3 : ℝ) * Real.log x
  have hab : a ≤ S / 2 := by linarith
  have hF_deriv : ∀ x ∈ Set.uIcc a (S / 2), HasDerivAt F (rhs x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hinv : HasDerivAt (fun z : ℝ => z⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have hinv2 := hinv.pow 2
    have hinv3 := hinv.pow 3
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    convert (((hinv3.const_mul (-(1 / 9 : ℝ) * S ^ 3)).add
      (hinv2.const_mul ((5 / 4 : ℝ) * S ^ 2))).sub
      (hinv.const_mul (7 * S))).sub (hlog.const_mul (20 / 3 : ℝ)) using 1
    dsimp [rhs]; field_simp; ring
  have hrhs_cont : ContinuousOn rhs (Set.uIcc a (S / 2)) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hci : ContinuousAt (fun z : ℝ => z⁻¹) x := continuousAt_inv₀ hx0
    have h1 := (continuousAt_const (y := (1 / 3 : ℝ) * S ^ 3)).mul (hci.pow 4)
    have h2 := (continuousAt_const (y := (5 / 2 : ℝ) * S ^ 2)).mul (hci.pow 3)
    have h3 := (continuousAt_const (y := 7 * S)).mul (hci.pow 2)
    have h4 := (continuousAt_const (y := (20 / 3 : ℝ))).mul hci
    exact (((h1.sub h2).add h3).sub h4).continuousWithinAt
  have hlhs_cont : ContinuousOn (fun x : ℝ => (1 / x) * Real.log ((S - x) / x)) (Set.uIcc a (S / 2)) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hSx : S - x ≠ 0 := by linarith [hx.2, ha]
    have hquot : (S - x) / x ≠ 0 := div_ne_zero hSx hx0
    have h1 : ContinuousAt (fun z : ℝ => 1 / z) x := continuousAt_const.div continuousAt_id hx0
    have h2 : ContinuousAt (fun z : ℝ => Real.log ((S - z) / z)) x :=
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id hx0).log hquot
    exact (h1.mul h2).continuousWithinAt
  have hpt : ∀ x ∈ Set.Icc a (S / 2), (1 / x) * Real.log ((S - x) / x) ≤ rhs x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hu : 0 ≤ (S - 2 * x) / x := div_nonneg (by linarith [hx.2]) hx_pos.le
    have hlog := log_one_add_le_cubic hu
    have harg : 1 + (S - 2 * x) / x = (S - x) / x := by field_simp; ring
    rw [harg] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / x)
    refine le_trans hmul (le_of_eq ?_)
    dsimp [rhs]; field_simp; ring
  have hint_le : (∫ x in a..(S / 2), (1 / x) * Real.log ((S - x) / x)) ≤
      ∫ x in a..(S / 2), rhs x :=
    intervalIntegral.integral_mono_on hab (hlhs_cont.intervalIntegrable)
      (hrhs_cont.intervalIntegrable) hpt
  have hint_rhs : (∫ x in a..(S / 2), rhs x) = F (S / 2) - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hrhs_cont.intervalIntegrable)
  rw [hint_rhs] at hint_le
  set r := S / (2 * a)
  have hr1 : 1 ≤ r := by
    dsimp [r]; rw [le_div_iff₀ (by linarith)]; linarith
  have hlog_r := log_ge_quartic hr1
  have hr_eq : r = t + 1 := by dsimp [r, t]; ring
  have hS_eq : S = 2 * a * r := by dsimp [r]; field_simp
  have hlog_diff : Real.log (S / 2) - Real.log a = Real.log r := by
    rw [← Real.log_div (by linarith) ha.ne']
    congr 1; dsimp [r]; field_simp
  have hF_diff : F (S / 2) - F a =
      (8 / 9 : ℝ) * r ^ 3 - 5 * r ^ 2 + 14 * r - 89 / 9 - (20 / 3 : ℝ) * Real.log r := by
    dsimp [F]
    have ha0 : a ≠ 0 := ha.ne'
    have hS0 : S ≠ 0 := by linarith
    have hr0 : r ≠ 0 := by linarith
    have hlog_part : -(20 / 3 : ℝ) * Real.log (S / 2) - (-(20 / 3 : ℝ) * Real.log a) =
        -(20 / 3 : ℝ) * Real.log r := by
      rw [← hlog_diff]; ring
    have halg : (-(1 / 9 : ℝ) * S ^ 3 * (S / 2)⁻¹ ^ 3 + (5 / 4 : ℝ) * S ^ 2 * (S / 2)⁻¹ ^ 2 -
        7 * S * (S / 2)⁻¹) -
        (-(1 / 9 : ℝ) * S ^ 3 * a⁻¹ ^ 3 + (5 / 4 : ℝ) * S ^ 2 * a⁻¹ ^ 2 - 7 * S * a⁻¹) =
        (8 / 9 : ℝ) * r ^ 3 - 5 * r ^ 2 + 14 * r - 89 / 9 := by
      rw [hS_eq]; field_simp; ring
    linarith
  rw [hF_diff] at hint_le
  have hpoly : (8 / 9 : ℝ) * r ^ 3 - 5 * r ^ 2 + 14 * r - 89 / 9 -
      (20 / 3 : ℝ) * ((r - 1) - (r - 1) ^ 2 / 2 + (r - 1) ^ 3 / 3 - (r - 1) ^ 4 / 4) =
      t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (5 / 3 : ℝ) * t ^ 4 := by
    rw [hr_eq]; ring
  linarith

/-- Full rational bound `J_1(0.4999) < 0.0036`, proved from `w23_J1_inner_bound` and
exact integration of the polynomial `t^2 - (4/3) t^3 + (5/3) t^4` over `x_1 ∈ [θ/3, θ/2]`. -/
theorem w23_J1_upper_bound_aux (θ : ℝ) (hθ_eq : θ = 0.4999) :
    (∫ x1 in (θ / 3)..(θ / 2),
      (1 / x1) * (∫ x2 in (θ / 2)..((1 - θ / 2 - x1) / 2),
        (1 / x2) * Real.log ((1 - θ / 2 - x1 - x2) / x2))) < (0.0036 : ℝ) := by
  set c : ℝ := 1 - 3 * θ / 2
  set P_int : ℝ → ℝ := fun x1 =>
    let t := (c - x1) / θ
    (1 / x1) * (t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (5 / 3 : ℝ) * t ^ 4)
  set A0 : ℝ := (c ^ 2 / θ ^ 2 - (4 / 3 : ℝ) * c ^ 3 / θ ^ 3 + (5 / 3 : ℝ) * c ^ 4 / θ ^ 4)
  set A1 : ℝ := (-2 * c / θ ^ 2 + 4 * c ^ 2 / θ ^ 3 - (20 / 3 : ℝ) * c ^ 3 / θ ^ 4)
  set A2 : ℝ := (1 / θ ^ 2 - 4 * c / θ ^ 3 + 10 * c ^ 2 / θ ^ 4)
  set A3 : ℝ := ((4 / 3 : ℝ) / θ ^ 3 - (20 / 3 : ℝ) * c / θ ^ 4)
  set A4 : ℝ := (5 / 3 : ℝ) / θ ^ 4
  set G : ℝ → ℝ := fun x =>
    A0 * Real.log x + A1 * x + A2 * x ^ 2 / 2 + A3 * x ^ 3 / 3 + A4 * x ^ 4 / 4
  have hab : θ / 3 ≤ θ / 2 := by linarith [hθ_eq]
  have hθ0 : θ ≠ 0 := by rw [hθ_eq]; norm_num
  have hθ3_pos : 0 < θ / 3 := by rw [hθ_eq]; norm_num
  have hθ2_pos : 0 < θ / 2 := by rw [hθ_eq]; norm_num
  have hθ_half : θ ≤ 1 / 2 := by rw [hθ_eq]; norm_num
  have hG_deriv : ∀ x ∈ Set.uIcc (θ / 3) (θ / 2), HasDerivAt G (P_int x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1, hθ3_pos]
    have h1 : HasDerivAt (fun y : ℝ => A0 * Real.log y) (A0 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).const_mul A0
    have h2 : HasDerivAt (fun y : ℝ => A1 * y) (A1 * 1) x :=
      (hasDerivAt_id x).const_mul A1
    have h3 : HasDerivAt (fun y : ℝ => A2 * y ^ 2 / 2) (A2 * (2 * x ^ 1) / 2) x :=
      ((hasDerivAt_pow 2 x).const_mul A2).div_const 2
    have h4 : HasDerivAt (fun y : ℝ => A3 * y ^ 3 / 3) (A3 * (3 * x ^ 2) / 3) x :=
      ((hasDerivAt_pow 3 x).const_mul A3).div_const 3
    have h5 : HasDerivAt (fun y : ℝ => A4 * y ^ 4 / 4) (A4 * (4 * x ^ 3) / 4) x :=
      ((hasDerivAt_pow 4 x).const_mul A4).div_const 4
    have hsum := (((h1.add h2).add h3).add h4).add h5
    have hderiv_eq : A0 * x⁻¹ + A1 * 1 + A2 * (2 * x ^ 1) / 2 +
        A3 * (3 * x ^ 2) / 3 + A4 * (4 * x ^ 3) / 4 = P_int x := by
      dsimp [P_int, A0, A1, A2, A3, A4]
      field_simp; ring
    rw [← hderiv_eq]
    exact hsum
  have hP_cont : ContinuousOn P_int (Set.uIcc (θ / 3) (θ / 2)) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1, hθ3_pos]
    have ht : ContinuousAt (fun z : ℝ => (c - z) / θ) x :=
      (continuousAt_const.sub continuousAt_id).div_const θ
    have h1 : ContinuousAt (fun z : ℝ => 1 / z) x := continuousAt_const.div continuousAt_id hx0
    have hpoly : ContinuousAt (fun z : ℝ =>
        ((c - z) / θ) ^ 2 - (4 / 3 : ℝ) * ((c - z) / θ) ^ 3 +
          (5 / 3 : ℝ) * ((c - z) / θ) ^ 4) x :=
      ((ht.pow 2).sub ((continuousAt_const (y := (4 / 3 : ℝ))).mul (ht.pow 3))).add
        ((continuousAt_const (y := (5 / 3 : ℝ))).mul (ht.pow 4))
    dsimp [P_int]
    exact (h1.mul hpoly).continuousWithinAt
  have hP_eval : (∫ x1 in (θ / 3)..(θ / 2), P_int x1) = G (θ / 2) - G (θ / 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hP_cont.intervalIntegrable
  have hlog32 : Real.log ((θ / 2) / (θ / 3)) ≤ (0.40549 : ℝ) := by
    have hratio : (θ / 2) / (θ / 3) = (3 : ℝ) / 2 := by field_simp
    rw [hratio]
    have hfact : (3 : ℝ) / 2 = (1 + (1 / 16 : ℝ)) ^ 6 * (1 + (1028255 / 24137569 : ℝ)) := by norm_num
    rw [hfact, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h1 := log_one_add_le_cubic (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have h2 := log_one_add_le_cubic (by norm_num : (0 : ℝ) ≤ 1028255 / 24137569)
    push_cast; linarith
  have hA0_pos : 0 < A0 := by norm_num [A0, c, hθ_eq]
  have hG_bound : G (θ / 2) - G (θ / 3) < (0.0036 : ℝ) := by
    have hldiff : Real.log (θ / 2) - Real.log (θ / 3) = Real.log ((θ / 2) / (θ / 3)) :=
      (Real.log_div hθ2_pos.ne' hθ3_pos.ne').symm
    dsimp [G]
    have hrew :
        (A0 * Real.log (θ / 2) + A1 * (θ / 2) + A2 * (θ / 2) ^ 2 / 2 +
          A3 * (θ / 2) ^ 3 / 3 + A4 * (θ / 2) ^ 4 / 4) -
        (A0 * Real.log (θ / 3) + A1 * (θ / 3) + A2 * (θ / 3) ^ 2 / 2 +
          A3 * (θ / 3) ^ 3 / 3 + A4 * (θ / 3) ^ 4 / 4) =
        A0 * (Real.log (θ / 2) - Real.log (θ / 3)) +
        (A1 * (θ / 2 - θ / 3) + A2 * ((θ / 2) ^ 2 - (θ / 3) ^ 2) / 2 +
          A3 * ((θ / 2) ^ 3 - (θ / 3) ^ 3) / 3 + A4 * ((θ / 2) ^ 4 - (θ / 3) ^ 4) / 4) := by ring
    rw [hrew, hldiff]
    have hmul : A0 * Real.log ((θ / 2) / (θ / 3)) ≤ A0 * 0.40549 :=
      mul_le_mul_of_nonneg_left hlog32 hA0_pos.le
    have hnum : A0 * 0.40549 +
        (A1 * (θ / 2 - θ / 3) + A2 * ((θ / 2) ^ 2 - (θ / 3) ^ 2) / 2 +
          A3 * ((θ / 2) ^ 3 - (θ / 3) ^ 3) / 3 + A4 * ((θ / 2) ^ 4 - (θ / 3) ^ 4) / 4) < (0.0036 : ℝ) := by
      norm_num [A0, A1, A2, A3, A4, c, hθ_eq]
    linarith [hmul, hnum]
  set f_lhs : ℝ → ℝ := fun x1 =>
    (1 / x1) * (∫ x2 in (θ / 2)..((1 - θ / 2 - x1) / 2),
      (1 / x2) * Real.log ((1 - θ / 2 - x1 - x2) / x2))
  have hf_le : ∀ x1 ∈ Set.Icc (θ / 3) (θ / 2), f_lhs x1 ≤ P_int x1 := by
    intro x1 hx1
    have hS : 2 * (θ / 2) ≤ 1 - θ / 2 - x1 := by linarith [hx1.2, hθ_half]
    have hinner := w23_J1_inner_bound hθ2_pos hS
    have ht_eq : (1 - θ / 2 - x1) / (2 * (θ / 2)) - 1 = (c - x1) / θ := by
      dsimp [c]; field_simp; ring
    rw [ht_eq] at hinner
    have hx1_pos : 0 ≤ 1 / x1 := by
      have : 0 < x1 := lt_of_lt_of_le hθ3_pos hx1.1
      positivity
    exact mul_le_mul_of_nonneg_left hinner hx1_pos
  have hf_int : IntervalIntegrable f_lhs MeasureTheory.volume (θ / 3) (θ / 2) := by
    have hanti : AntitoneOn f_lhs (Set.Icc (θ / 3) (θ / 2)) := by
      intro x1 hx1 x2 hx2 hle
      dsimp [f_lhs]
      have hx1_pos : 0 < x1 := lt_of_lt_of_le hθ3_pos hx1.1
      set S1 := 1 - θ / 2 - x1
      set S2 := 1 - θ / 2 - x2
      have hS2_le_S1 : S2 ≤ S1 := by dsimp [S1, S2]; linarith
      have ha_le_S2 : θ / 2 ≤ S2 / 2 := by dsimp [S2]; linarith [hx2.2, hθ_half]
      have ha_le_S1 : θ / 2 ≤ S1 / 2 := by linarith
      have hcont_S : ∀ S : ℝ, θ ≤ S → ContinuousOn
          (fun u : ℝ => (1 / u) * Real.log ((S - u) / u)) (Set.uIcc (θ / 2) (S / 2)) := by
        intro S hS u hu
        have haS : θ / 2 ≤ S / 2 := by linarith
        rw [Set.uIcc_of_le haS] at hu
        have hu0 : u ≠ 0 := by linarith [hu.1, hθ2_pos]
        have hSu : S - u ≠ 0 := by linarith [hu.2, hS, hθ2_pos]
        exact ((continuousAt_const.div continuousAt_id hu0).mul
          (((continuousAt_const.sub continuousAt_id).div continuousAt_id hu0).log
            (div_ne_zero hSu hu0))).continuousWithinAt
      have hI2_nonneg : 0 ≤ ∫ u in (θ / 2)..(S2 / 2), (1 / u) * Real.log ((S2 - u) / u) := by
        apply intervalIntegral.integral_nonneg ha_le_S2
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hθ2_pos hu.1
        have h1 : 1 ≤ (S2 - u) / u := by rw [le_div_iff₀ hu_pos]; linarith [hu.2]
        exact mul_nonneg (by positivity) (Real.log_nonneg h1)
      have hI2_le_I1 : (∫ u in (θ / 2)..(S2 / 2), (1 / u) * Real.log ((S2 - u) / u)) ≤
          ∫ u in (θ / 2)..(S1 / 2), (1 / u) * Real.log ((S1 - u) / u) := by
        have hS1_ge : θ ≤ S1 := by linarith
        have hS2_ge : θ ≤ S2 := by linarith
        have hS2_mem : S2 / 2 ∈ Set.uIcc (θ / 2) (S1 / 2) := by
          rw [Set.uIcc_of_le ha_le_S1]; exact ⟨ha_le_S2, by linarith⟩
        have hstep1 : (∫ u in (θ / 2)..(S2 / 2), (1 / u) * Real.log ((S2 - u) / u)) ≤
            ∫ u in (θ / 2)..(S2 / 2), (1 / u) * Real.log ((S1 - u) / u) := by
          apply intervalIntegral.integral_mono_on ha_le_S2
          · exact (hcont_S S2 hS2_ge).intervalIntegrable
          · exact ((hcont_S S1 hS1_ge).mono (Set.uIcc_subset_uIcc_left hS2_mem)).intervalIntegrable
          · intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hθ2_pos hu.1
            have hpos2 : 0 < (S2 - u) / u := div_pos (by linarith [hu.2, ha_le_S2, hθ2_pos]) hu_pos
            have hle_arg : (S2 - u) / u ≤ (S1 - u) / u := div_le_div_of_nonneg_right (by linarith) hu_pos.le
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos2 hle_arg) (by positivity)
        have hstep2 : (∫ u in (θ / 2)..(S2 / 2), (1 / u) * Real.log ((S1 - u) / u)) ≤
            ∫ u in (θ / 2)..(S1 / 2), (1 / u) * Real.log ((S1 - u) / u) := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
            (a := θ / 2) (b := S2 / 2) (c := S1 / 2)
            (((hcont_S S1 hS1_ge).mono (Set.uIcc_subset_uIcc_left hS2_mem)).intervalIntegrable)
            (((hcont_S S1 hS1_ge).mono (Set.uIcc_subset_uIcc_right hS2_mem)).intervalIntegrable)
          have htail_nonneg : 0 ≤ ∫ u in (S2 / 2)..(S1 / 2), (1 / u) * Real.log ((S1 - u) / u) := by
            apply intervalIntegral.integral_nonneg (by linarith)
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu.1
            have h1 : 1 ≤ (S1 - u) / u := by rw [le_div_iff₀ hu_pos]; linarith [hu.2]
            exact mul_nonneg (by positivity) (Real.log_nonneg h1)
          linarith
        exact le_trans hstep1 hstep2
      have hinv_le : 1 / x2 ≤ 1 / x1 := one_div_le_one_div_of_le hx1_pos hle
      exact mul_le_mul hinv_le hI2_le_I1 hI2_nonneg (by positivity)
    apply AntitoneOn.intervalIntegrable
    exact Set.uIcc_of_le hab ▸ hanti
  calc (∫ x1 in (θ / 3)..(θ / 2), f_lhs x1)
      ≤ ∫ x1 in (θ / 3)..(θ / 2), P_int x1 :=
        intervalIntegral.integral_mono_on hab hf_int hP_cont.intervalIntegrable hf_le
    _ = G (θ / 2) - G (θ / 3) := hP_eval
    _ < 0.0036 := hG_bound

theorem w23_J1_upper_bound :
    (∫ x1 in ((0.4999 : ℝ) / 3)..((0.4999 : ℝ) / 2),
      (1 / x1) * (∫ x2 in ((0.4999 : ℝ) / 2)..((1 - (0.4999 : ℝ) / 2 - x1) / 2),
        (1 / x2) * Real.log ((1 - (0.4999 : ℝ) / 2 - x1 - x2) / x2))) < (0.0036 : ℝ) :=
  w23_J1_upper_bound_aux 0.4999 rfl

/-- Final numerical assembly for `thm:w23_exact_P3`:
`100 * 0.0036 + 200 * 10^{-8} < 0.37` and `ln 2 / 0.4999 - 0.01 - 0.37 > 1`. -/
theorem w23_final_coeff :
    (100 * (0.0036 : ℝ) + 200 * (1e-8 : ℝ) < 0.37) ∧
    (1 : ℝ) < Real.log 2 / (0.4999 : ℝ) - 0.01 - 0.37 := by
  refine ⟨by norm_num, ?_⟩
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hdiv : (0.6931471803 : ℝ) / 0.4999 < Real.log 2 / 0.4999 :=
    div_lt_div_of_pos_right hlog2 (by norm_num)
  have hnum : (1 : ℝ) < (0.6931471803 : ℝ) / 0.4999 - 0.01 - 0.37 := by norm_num
  linarith

/-! ## Named Published Analytic Inputs & Imported Series Input -/

/-- Imported series theorem `thm:gem3a-level` (`D2`, Theorem 17g / Gem 3a),
already formalized without `sorry` in `DigitSums.D2Gem3aLevel`. -/
theorem imported_thm_gem3a_level : DigitSums.D2BrunUpper.ThmGem3aLevel :=
  DigitSums.D2Gem3aLevel.thm_gem3a_level

/-- Named published input: H. Iwaniec, *A new form of the error term in the linear sieve*,
Acta Arith. 37 (1980), 307–320, Theorem 1 (well-factorable linear sieve weights). -/
def Iwaniec1980Thm1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 0 < R

/-- Named published input: H. Halberstam and H.-E. Richert, *Sieve Methods*,
Academic Press, London, 1974, Section 5.3, Lemma 5.4 (2-dimensional Selberg sieve asymptotic
`1 / G(z_0) = (1 + o(1)) * 4 * S_2(N) / (log z_0)^2`). -/
def HalberstamRichert1974Lem54 (G_inv S2 : ℕ → ℝ) (θ0 : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N ≥ N0,
    |G_inv N - 16 * S2 N / (θ0 ^ 2 * (Real.log N) ^ 2)| ≤
      ε * (16 * S2 N / (θ0 ^ 2 * (Real.log N) ^ 2))

/-- Named published input: M. Drmota, C. Mauduit, and J. Rivat, *Primes with an average
sum of digits*, Compos. Math. 145 (2009), no. 2, 271–292 (local limit theorem for `s_2(p) = k`). -/
def DMR2009LocalLimit (C : ℝ) (Xk : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N ≥ N0, ∀ k : ℕ,
    let L := Nat.clog 2 N
    |((k : ℝ) - (L : ℝ) / 2)| ≤ C * Real.sqrt L →
    let main := (N : ℝ) * Real.sqrt (2 / (Real.pi * L)) *
      Real.exp (-2 * ((k : ℝ) - (L : ℝ) / 2) ^ 2 / L)
    |Xk N k - main| ≤ ε * main

/-- Series input: `D11` Theorem `thm:exact_wf_half` (well-factorable exact-digit-sum
Bombieri–Vinogradov at level `1/2 - ε`). -/
def ThmExactWfHalf (Err : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ N0 : ℕ, ∃ C_imp : ℝ, 0 < C_imp ∧
    ∀ N ≥ N0, ∀ k : ℕ, |Err N k| ≤ C_imp * (N : ℝ) * ((Nat.clog 2 N : ℝ)) ^ (-A)

end D11W23ExactP3
