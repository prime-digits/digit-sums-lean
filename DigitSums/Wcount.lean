import Mathlib

/-!
# Paper IIa, Corollary `cor:Wcount`: from logarithmic weights to prime factors

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Corollary `cor:Wcount`.

With `w_p = 1 - log p / log y`: if every prime factor of `a'` is at least `z`, the primes in
`[z, y)` divide `a'` at most once, and `∑_{z ≤ p < y, p ∣ a'} w_p < η`, then
`Ω(a') < η + log a' / log y` (`omega_lt_of_weights`). With `a' < 2^{L+4}` and
`y = 2^{⌊θL⌋/u}` this gives `Ω(a') < η + u(L + 4)/(θL - 1)`, and the same for `b'` with `η/c`
and for the sum when `c = 1` (`cor_Wcount`).

**The paper's proof** uses `a' ≤ ρ₁ + 2^e x < 2^{L+3}` (the shape of Lemma `lem:brunshape`,
`shape_lt_two_pow`) and `u(L + 3)/(θL - 1) ≤ u/θ + u(4 + 1/θ)/(θL)`, which holds exactly when
`θL ≥ 4 + 1/θ`: this is `cor_Wcount_stated`, the paper's three bounds verbatim. `cor_Wcount` is
the variant from `a' < 2^{L+4}` with `θL - 1` in the last denominator. The
proof of Theorem `thm:weighted` uses only that the last term tends to `0`, so nothing there
changes.
-/

namespace DigitSums

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The weight `w_p = 1 - log p / log y`. -/
noncomputable def wgtp (y : ℝ) (p : ℕ) : ℝ := 1 - Real.log p / Real.log y

/-- **The core of the corollary**: if the primes below `y` divide `a` at most once, then
`Ω(a) - log a / log y ≤ ∑_{p ∣ a, p < y} w_p`. -/
theorem omega_le_weights {a : ℕ} {y : ℝ} (ha : 1 ≤ a) (hy : 1 < y)
    (hsq : ∀ p ∈ a.primeFactors, (p : ℝ) < y → a.factorization p = 1) :
    (Ω a : ℝ) ≤ ∑ p ∈ a.primeFactors.filter (fun p : ℕ => (p : ℝ) < y), wgtp y p +
      Real.log a / Real.log y := by
  classical
  have hly : 0 < Real.log y := Real.log_pos hy
  have ha0 : a ≠ 0 := by omega
  -- `Ω(a) = ∑ v_p` and `log a = ∑ v_p log p`
  have hΩ : (Ω a : ℝ) = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum]; push_cast; rfl
  have hlog : Real.log a = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * Real.log p := by
    have h := Nat.prod_factorization_pow_eq_self ha0
    rw [Finsupp.prod] at h
    have : (a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) ^ a.factorization p) := by
      conv_lhs => rw [← h]
      push_cast; rfl
    rw [this, Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
    apply sum_congr rfl
    intro p _
    rw [Real.log_pow]
  -- `Ω(a) - log a / log y = ∑ v_p w_p`
  have hsplit : (Ω a : ℝ) - Real.log a / Real.log y =
      ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * wgtp y p := by
    rw [hΩ, hlog, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold wgtp; field_simp
  have hterm : ∀ p ∈ a.primeFactors, (a.factorization p : ℝ) * wgtp y p ≤
      if (p : ℝ) < y then wgtp y p else 0 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    split_ifs with hpy
    · rw [hsq p hp hpy]; simp
    · push Not at hpy
      have : wgtp y p ≤ 0 := by
        unfold wgtp
        have : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hpy
        rw [sub_nonpos, le_div_iff₀ hly]; linarith
      have : (0 : ℝ) ≤ a.factorization p := by positivity
      nlinarith
  have hsum := sum_le_sum hterm
  rw [← sum_filter] at hsum
  linarith

/-- **Corollary `cor:Wcount`**, in the form its proof gives. Let `a, b ≥ 1` have all prime factors
at least `z`, let the primes in `[z, y)` divide each at most once, and let
`∑_{z ≤ p < y, p ∣ a} w_p + c ∑_{z ≤ p < y, p ∣ b} w_p < η` with `c > 0`. If `a, b < 2^{L+4}` and
`y = 2^{⌊θL⌋/u}` with `u > 0`, `θL > 1`, then `Ω(a) < η + u(L + 4)/(θL - 1)`,
`Ω(b) < η/c + u(L + 4)/(θL - 1)`, and, if `c = 1`, `Ω(a) + Ω(b) < η + 2u(L + 4)/(θL - 1)`.
(Note `u(L + 4)/(θL - 1) = u/θ + u(4 + 1/θ)/(θL - 1)`.) -/
theorem cor_Wcount {a b L : ℕ} {z y η c u θ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 0 < u) (hθL : 1 < θ * L) (hy : y = (2 : ℝ) ^ ((⌊θ * L⌋₊ : ℝ) / u))
    (haL : a < 2 ^ (L + 4)) (hbL : b < 2 ^ (L + 4))
    (hza : ∀ p ∈ a.primeFactors, z ≤ (p : ℝ)) (hzb : ∀ p ∈ b.primeFactors, z ≤ (p : ℝ))
    (hsqa : ∀ p ∈ a.primeFactors, (p : ℝ) < y → a.factorization p = 1)
    (hsqb : ∀ p ∈ b.primeFactors, (p : ℝ) < y → b.factorization p = 1)
    (hc : 0 < c)
    (hW : ∑ p ∈ a.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p +
        c * ∑ p ∈ b.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p < η) :
    (Ω a : ℝ) < η + u * (L + 4) / (θ * L - 1) ∧
    (Ω b : ℝ) < η / c + u * (L + 4) / (θ * L - 1) ∧
    (c = 1 → (Ω a : ℝ) + Ω b < η + 2 * (u * (L + 4) / (θ * L - 1))) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : θ * L - 1 < (⌊θ * L⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (θ * L); linarith
  have hfl0 : 0 < (⌊θ * L⌋₊ : ℝ) := by linarith
  have hlogy : Real.log y = (⌊θ * L⌋₊ : ℝ) / u * Real.log 2 := by
    rw [hy, Real.log_rpow (by norm_num)]
  have hly : 0 < Real.log y := by rw [hlogy]; positivity
  have hy1 : 1 < y := by
    rw [hy]; exact Real.one_lt_rpow (by norm_num) (by positivity)
  -- `log x / log y < u (L + 4)/(θL - 1)` for `1 ≤ x < 2^{L+4}`
  have hratio : ∀ x : ℕ, 1 ≤ x → x < 2 ^ (L + 4) →
      Real.log x / Real.log y < u * (L + 4) / (θ * L - 1) := by
    intro x hx1 hxL
    have hlx : Real.log x < (L + 4) * Real.log 2 := by
      have : (x : ℝ) < (2 : ℝ) ^ (L + 4) := by exact_mod_cast hxL
      have h := Real.log_lt_log (by exact_mod_cast hx1) this
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
    rw [div_lt_div_iff₀ hly (by linarith), hlogy]
    calc Real.log x * (θ * L - 1) ≤ Real.log x * (⌊θ * L⌋₊ : ℝ) := by gcongr
      _ < (L + 4) * Real.log 2 * (⌊θ * L⌋₊ : ℝ) := by
          exact mul_lt_mul_of_pos_right hlx hfl0
      _ = u * (L + 4) * ((⌊θ * L⌋₊ : ℝ) / u * Real.log 2) := by field_simp
  -- the weights of the primes below `y` are nonnegative, and the sums are over `[z, y)`
  have hw0 : ∀ p : ℕ, 1 ≤ p → (p : ℝ) < y → 0 ≤ wgtp y p := by
    intro p hp hpy
    unfold wgtp
    have : Real.log p ≤ Real.log y := Real.log_le_log (by exact_mod_cast hp) hpy.le
    rw [sub_nonneg, div_le_one hly]; exact this
  have hfilt : ∀ x : ℕ, (∀ p ∈ x.primeFactors, z ≤ (p : ℝ)) →
      x.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
        x.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y) := by
    intro x hz
    apply filter_congr
    intro p hp
    exact ⟨fun h => ⟨hz p hp, h⟩, fun h => h.2⟩
  set Sa := ∑ p ∈ a.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p
  set Sb := ∑ p ∈ b.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p
  have hSa0 : 0 ≤ Sa := sum_nonneg (fun p hp => by
    simp only [mem_filter] at hp
    exact hw0 p (Nat.prime_of_mem_primeFactors hp.1).one_lt.le hp.2.2)
  have hSb0 : 0 ≤ Sb := sum_nonneg (fun p hp => by
    simp only [mem_filter] at hp
    exact hw0 p (Nat.prime_of_mem_primeFactors hp.1).one_lt.le hp.2.2)
  have hΩa := omega_le_weights ha hy1 hsqa
  have hΩb := omega_le_weights hb hy1 hsqb
  rw [hfilt a hza] at hΩa
  rw [hfilt b hzb] at hΩb
  change (Ω a : ℝ) ≤ Sa + _ at hΩa
  change (Ω b : ℝ) ≤ Sb + _ at hΩb
  have hcSb : 0 ≤ c * Sb := mul_nonneg hc.le hSb0
  have hra := hratio a ha haL
  have hrb := hratio b hb hbL
  have hSb : Sb < η / c := by
    rw [lt_div_iff₀ hc]
    have : c * Sb < η := by linarith
    linarith
  refine ⟨by linarith, by linarith, fun hc1 => ?_⟩
  subst hc1
  linarith

/-- The summands of a shape of Lemma `lem:brunshape` are below `2^{L+e}`:
`ρ + 2^e x < 2^{L+e}` for `ρ < 2^e`, `x < 2^L`. -/
theorem shape_lt_two_pow {ρ e x L : ℕ} (hρ : ρ < 2 ^ e) (hx : x < 2 ^ L) :
    ρ + 2 ^ e * x < 2 ^ (L + e) := by
  have : 2 ^ e * x ≤ 2 ^ e * (2 ^ L - 1) := Nat.mul_le_mul_left _ (by omega)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have e1 : 2 ^ (L + e) = 2 ^ e * (2 ^ L - 1) + 2 ^ e := by
    rw [pow_add, Nat.mul_sub, mul_one, mul_comm]; have : 2 ^ e ≤ 2 ^ e * 2 ^ L :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  omega

/-- **Corollary `cor:Wcount` as stated in the paper**: in the situation of `cor_Wcount`, but with
`a, b < 2^{L+3}` (which the shape of Lemma `lem:brunshape` provides, `shape_lt_two_pow`) and for
`θL ≥ 4 + 1/θ` ("for large `L`"): `Ω(a) < η + u/θ + u(4 + 1/θ)/(θL)`,
`Ω(b) < η/c + u/θ + u(4 + 1/θ)/(θL)`, and, if `c = 1`,
`Ω(a) + Ω(b) < η + 2u/θ + 2u(4 + 1/θ)/(θL)`. -/
theorem cor_Wcount_stated {a b L : ℕ} {z y η c u θ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 0 < u) (hθ : 0 < θ) (hθL : 4 + 1 / θ ≤ θ * L)
    (hy : y = (2 : ℝ) ^ ((⌊θ * L⌋₊ : ℝ) / u))
    (haL : a < 2 ^ (L + 3)) (hbL : b < 2 ^ (L + 3))
    (hza : ∀ p ∈ a.primeFactors, z ≤ (p : ℝ)) (hzb : ∀ p ∈ b.primeFactors, z ≤ (p : ℝ))
    (hsqa : ∀ p ∈ a.primeFactors, (p : ℝ) < y → a.factorization p = 1)
    (hsqb : ∀ p ∈ b.primeFactors, (p : ℝ) < y → b.factorization p = 1)
    (hc : 0 < c)
    (hW : ∑ p ∈ a.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p +
        c * ∑ p ∈ b.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p < η) :
    (Ω a : ℝ) < η + u / θ + u * (4 + 1 / θ) / (θ * L) ∧
    (Ω b : ℝ) < η / c + u / θ + u * (4 + 1 / θ) / (θ * L) ∧
    (c = 1 → (Ω a : ℝ) + Ω b < η + 2 * u / θ + 2 * u * (4 + 1 / θ) / (θ * L)) := by
  classical
  have h1θ : 0 < 1 / θ := by positivity
  have hθL1 : 1 < θ * L := by linarith
  have hθL0 : 0 < θ * L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : θ * L - 1 < (⌊θ * L⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (θ * L); linarith
  have hfl0 : 0 < (⌊θ * L⌋₊ : ℝ) := by linarith
  have hlogy : Real.log y = (⌊θ * L⌋₊ : ℝ) / u * Real.log 2 := by
    rw [hy, Real.log_rpow (by norm_num)]
  have hly : 0 < Real.log y := by rw [hlogy]; positivity
  have hy1 : 1 < y := by
    rw [hy]; exact Real.one_lt_rpow (by norm_num) (by positivity)
  -- the comparison `u(L + 3)/(θL - 1) ≤ u/θ + u(4 + 1/θ)/(θL)`
  have hcmp : u * (L + 3) / (θ * L - 1) ≤ u / θ + u * (4 + 1 / θ) / (θ * L) := by
    have hd1 : 0 < θ * L - 1 := by linarith
    rw [div_add_div _ _ hθ.ne' hθL0.ne', div_le_div_iff₀ hd1 (by positivity)]
    have hθinv : θ * (1 / θ) = 1 := by field_simp
    have key : 4 * θ + 1 ≤ θ * (θ * L) := by
      have h := mul_le_mul_of_nonneg_left hθL hθ.le
      rw [mul_add, hθinv] at h; linarith
    have hexp : (u * (θ * L) + θ * (u * (4 + 1 / θ))) * (θ * L - 1) -
        u * (L + 3) * (θ * (θ * L)) = u * (θ * (θ * L) - 4 * θ - 1) := by
      field_simp; ring
    nlinarith [mul_nonneg hu.le (sub_nonneg.2 key)]
  have hratio : ∀ x : ℕ, 1 ≤ x → x < 2 ^ (L + 3) →
      Real.log x / Real.log y < u / θ + u * (4 + 1 / θ) / (θ * L) := by
    intro x hx1 hxL
    have hlx : Real.log x < (L + 3) * Real.log 2 := by
      have : (x : ℝ) < (2 : ℝ) ^ (L + 3) := by exact_mod_cast hxL
      have h := Real.log_lt_log (by exact_mod_cast hx1) this
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
    refine lt_of_lt_of_le ?_ hcmp
    rw [div_lt_div_iff₀ hly (by linarith), hlogy]
    calc Real.log x * (θ * L - 1) ≤ Real.log x * (⌊θ * L⌋₊ : ℝ) := by gcongr
      _ < (L + 3) * Real.log 2 * (⌊θ * L⌋₊ : ℝ) := by
          exact mul_lt_mul_of_pos_right hlx hfl0
      _ = u * (L + 3) * ((⌊θ * L⌋₊ : ℝ) / u * Real.log 2) := by field_simp
  have hw0 : ∀ p : ℕ, 1 ≤ p → (p : ℝ) < y → 0 ≤ wgtp y p := by
    intro p hp hpy
    unfold wgtp
    have : Real.log p ≤ Real.log y := Real.log_le_log (by exact_mod_cast hp) hpy.le
    rw [sub_nonneg, div_le_one hly]; exact this
  have hfilt : ∀ x : ℕ, (∀ p ∈ x.primeFactors, z ≤ (p : ℝ)) →
      x.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
        x.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y) := by
    intro x hz
    apply filter_congr
    intro p hp
    exact ⟨fun h => ⟨hz p hp, h⟩, fun h => h.2⟩
  set Sa := ∑ p ∈ a.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p
  set Sb := ∑ p ∈ b.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y), wgtp y p
  have hSa0 : 0 ≤ Sa := sum_nonneg (fun p hp => by
    simp only [mem_filter] at hp
    exact hw0 p (Nat.prime_of_mem_primeFactors hp.1).one_lt.le hp.2.2)
  have hSb0 : 0 ≤ Sb := sum_nonneg (fun p hp => by
    simp only [mem_filter] at hp
    exact hw0 p (Nat.prime_of_mem_primeFactors hp.1).one_lt.le hp.2.2)
  have hΩa := omega_le_weights ha hy1 hsqa
  have hΩb := omega_le_weights hb hy1 hsqb
  rw [hfilt a hza] at hΩa
  rw [hfilt b hzb] at hΩb
  change (Ω a : ℝ) ≤ Sa + _ at hΩa
  change (Ω b : ℝ) ≤ Sb + _ at hΩb
  have hcSb : 0 ≤ c * Sb := mul_nonneg hc.le hSb0
  have hra := hratio a ha haL
  have hrb := hratio b hb hbL
  have hSb : Sb < η / c := by
    rw [lt_div_iff₀ hc]
    have : c * Sb < η := by linarith
    linarith
  refine ⟨by linarith, by linarith, fun hc1 => ?_⟩
  subst hc1
  have e1 : 2 * u / θ = u / θ + u / θ := by ring
  have e2 : 2 * u * (4 + 1 / θ) / (θ * L) =
      u * (4 + 1 / θ) / (θ * L) + u * (4 + 1 / θ) / (θ * L) := by ring
  linarith

end DigitSums

#print axioms DigitSums.cor_Wcount
#print axioms DigitSums.cor_Wcount_stated
