import Mathlib

/-!
# Q13206: major/minor arc bookkeeping of Step 2 of `thm:collective-level` (Paper 1 v7.5)

Real-arithmetic and Diophantine bookkeeping, with `R = √N`, `K = K₁ = V₁ = (N/q²)^{1/4}` encoded by
`K⁴q² = N`, `K ≥ 1`:

* major arcs `‖β - h/(qs)‖ ≤ 2V₁/N` (`s ≤ K₁`) are pairwise disjoint (centres `≥ N^{-1/2} > 4V₁/N`);
* Dirichlet on `q²β` (cap `√N/q ≥ 1`) off the major arcs: `β = h/(q²s)+η`, `(h,s)=1`, `s ≤ √N/q`,
  `|η| ≤ 1/(qs√N)`;
* the three size facts `s(1+N|η|) ≤ 3√N/q` (major), `≤ 2√N/q` (minor), and `q²s ≤ N`.
-/

open Real

namespace DigitSums.H1.Q13206.ArcBookkeeping

/-- Two distinct fractions `h/(qs)`, `h'/(qs')` (distinct mod 1) are `≥ 1/(qss')` apart. -/
theorem frac_sep (q s s' : ℕ) (hq : 0 < q) (hs : 0 < s) (hs' : 0 < s') (h h' : ℤ)
    (hne : ∀ k : ℤ, h * s' - h' * s ≠ k * (q * s * s')) (k : ℤ) :
    1 / ((q : ℝ) * s * s') ≤ |(h : ℝ) / (q * s) - h' / (q * s') - k| := by
  have hqs : (0 : ℝ) < q * s * s' := by positivity
  have hx : (h : ℝ) / (q * s) - h' / (q * s') - k =
      ((h * s' - h' * s - k * (q * s * s') : ℤ) : ℝ) / (q * s * s') := by
    have : (q : ℝ) ≠ 0 := by positivity
    have : (s : ℝ) ≠ 0 := by positivity
    have : (s' : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hx, abs_div, abs_of_pos hqs]
  apply div_le_div_of_nonneg_right _ hqs.le
  have hz : (h * s' - h' * s - k * (q * s * s') : ℤ) ≠ 0 := fun h0 => hne k (by linarith)
  have : (1 : ℤ) ≤ |(h * s' - h' * s - k * (q * s * s') : ℤ)| := Int.one_le_abs hz
  exact_mod_cast this

/-- The separation `1/(qss') ≥ N^{-1/2}` for `s, s' ≤ K`, and `N^{-1/2} > 4K/N`. -/
theorem arcs_disjoint (q s s' : ℕ) (K N : ℝ) (hq : 0 < q) (hs : 0 < s) (hs' : 0 < s')
    (hK1 : 1 ≤ K) (hK : K ^ 4 * (q : ℝ) ^ 2 = N) (hN : 256 < N)
    (hsK : (s : ℝ) ≤ K) (hs'K : (s' : ℝ) ≤ K) (h h' : ℤ)
    (hne : ∀ k : ℤ, h * s' - h' * s ≠ k * (q * s * s')) (k : ℤ) :
    4 * K / N < |(h : ℝ) / (q * s) - h' / (q * s') - k| := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsep := frac_sep q s s' hq hs hs' h h' hne k
  -- R := K² q, so R² = N
  set R : ℝ := K ^ 2 * q with hR
  have hR2 : R ^ 2 = N := by rw [hR, ← hK]; ring
  have hRpos : 0 < R := by positivity
  have h4 : 4 < K * q := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have hKle : K ≤ 4 := by nlinarith
    have : K ^ 4 * (q : ℝ) ^ 2 ≤ 256 := by
      have h1 : K * q ≤ 4 := hcon
      have h2 : (K * q) ^ 2 ≤ 16 := by nlinarith [mul_pos (by linarith : (0:ℝ) < K) (by linarith : (0:ℝ) < q)]
      have h3 : K ^ 2 ≤ 16 := by nlinarith
      calc K ^ 4 * (q : ℝ) ^ 2 = K ^ 2 * (K * q) ^ 2 := by ring
        _ ≤ 16 * 16 := by
          apply mul_le_mul h3 h2 (by positivity) (by norm_num)
        _ = 256 := by norm_num
    linarith
  have h1 : 1 / R ≤ 1 / ((q : ℝ) * s * s') := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (q : ℝ) * s * s' ≤ q * K * K := by
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      have hs0' : (0 : ℝ) < s' := by exact_mod_cast hs'
      calc (q : ℝ) * s * s' ≤ q * K * s' := by
            apply mul_le_mul_of_nonneg_right _ hs0'.le
            exact mul_le_mul_of_nonneg_left hsK (by positivity)
        _ ≤ q * K * K := mul_le_mul_of_nonneg_left hs'K (by positivity)
    calc (q : ℝ) * s * s' ≤ q * K * K := this
      _ = R := by rw [hR]; ring
  have h2 : 4 * K / N < 1 / R := by
    rw [div_lt_div_iff₀ (by linarith) hRpos, ← hR2]
    have : 4 * K * R < R * R := by
      have : 4 * K < R := by
        calc 4 * K < K * q * K := by nlinarith
          _ = R := by rw [hR]; ring
      nlinarith
    nlinarith
  linarith

/-- Dirichlet approximation of `q²β` with cap `√N/q`, reduced to lowest terms. -/
theorem dirichlet_minor (β : ℝ) (q : ℕ) (R : ℝ) (hq : 0 < q) (hR : (q : ℝ) ≤ R) :
    ∃ (s : ℕ) (h : ℤ), 0 < s ∧ (s : ℝ) ≤ R / q ∧ Int.gcd h s = 1 ∧
      |β - h / ((q : ℝ) ^ 2 * s)| ≤ 1 / (q * s * R) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hRq : 1 ≤ R / q := by rw [le_div_iff₀ hq0]; linarith
  set n : ℕ := ⌊R / q⌋₊ with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by simpa using hRq)
  have hnR : R / q < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((q : ℝ) ^ 2 * β) (n := n) hn1
  -- reduce to lowest terms
  set g : ℕ := Int.gcd j k with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨j', hj'⟩ : (g : ℤ) ∣ j := Int.gcd_dvd_left j k
  obtain ⟨k', hk'⟩ : (g : ℤ) ∣ k := Int.gcd_dvd_right j k
  have hk'pos : 0 < k' := by
    by_contra hneg; have hneg := not_lt.1 hneg
    have : (g : ℤ) * k' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    omega
  have hcop : Int.gcd j' k' = 1 := by
    have h1 : Int.gcd j k = g * Int.gcd j' k' := by
      rw [hj', hk', Int.gcd_mul_left]; simp
    have : g * Int.gcd j' k' = g * 1 := by rw [← h1, ← hg]; ring
    exact Nat.eq_of_mul_eq_mul_left hgpos this
  refine ⟨k'.toNat, j', by omega, ?_, by rw [Int.toNat_of_nonneg hk'pos.le]; exact hcop, ?_⟩
  · have hkk : (k' : ℝ) ≤ n := by
      have : (k' : ℤ) ≤ n := by nlinarith
      exact_mod_cast this
    have : ((k'.toNat : ℕ) : ℝ) = k' := by
      have := Int.toNat_of_nonneg hk'pos.le
      exact_mod_cast this
    rw [this]
    calc (k' : ℝ) ≤ n := hkk
      _ ≤ R / q := by rw [hn]; exact Nat.floor_le (by positivity)
  · have hs : ((k'.toNat : ℕ) : ℝ) = k' := by
      have := Int.toNat_of_nonneg hk'pos.le
      exact_mod_cast this
    rw [hs]
    have hk'r : (0 : ℝ) < k' := by exact_mod_cast hk'pos
    have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
    -- |g k' q²β - g j'| ≤ 1/(n+1)
    have hj'r : (j : ℝ) = g * j' := by rw [hj']; push_cast; ring
    have hkr : (k : ℝ) = g * k' := by rw [hk']; push_cast; ring
    rw [hj'r, hkr] at hjk
    have h1 : |(k' : ℝ) * ((q : ℝ) ^ 2 * β) - j'| ≤ 1 / (n + 1) := by
      have : |(g : ℝ) * ((k' : ℝ) * ((q : ℝ) ^ 2 * β) - j')| ≤ 1 / (n + 1) := by
        have e : (g : ℝ) * k' * ((q : ℝ) ^ 2 * β) - g * j' =
            g * ((k' : ℝ) * ((q : ℝ) ^ 2 * β) - j') := by ring
        rw [← e]; exact hjk
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)] at this
      calc _ ≤ (g : ℝ) * |(k' : ℝ) * ((q : ℝ) ^ 2 * β) - j'| := by
            nlinarith [abs_nonneg ((k' : ℝ) * ((q : ℝ) ^ 2 * β) - j')]
        _ ≤ _ := this
    have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have h2 : β - j' / ((q : ℝ) ^ 2 * k') = ((k' : ℝ) * ((q : ℝ) ^ 2 * β) - j') / ((q : ℝ) ^ 2 * k') := by
      field_simp
    rw [h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2 * k')]
    rw [div_le_iff₀ (by positivity)]
    have hnr : (0 : ℝ) < n + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1) < q / R := by
      rw [div_lt_div_iff₀ hnr (by linarith)]
      have := (div_lt_iff₀ hq0).1 (by simpa using hnR : R / q < n + 1)
      linarith
    calc |(k' : ℝ) * ((q : ℝ) ^ 2 * β) - j'| ≤ 1 / (n + 1) := h1
      _ ≤ q / R := h3.le
      _ = 1 / (q * k' * R) * ((q : ℝ) ^ 2 * k') := by
        have : (R : ℝ) ≠ 0 := by intro h0; rw [h0] at hR; linarith
        field_simp

/-! ### Size facts (squared form, avoiding square roots) -/

/-- Major arcs: `s ≤ K`, `|η| ≤ 2K/N`, `K ≥ 1` give `s(1+N|η|) ≤ 3K²`. -/
theorem size_major (s K N η : ℝ) (hs : s ≤ K) (hs0 : 0 ≤ s) (hK : 1 ≤ K) (hN : 0 < N)
    (hη : |η| ≤ 2 * K / N) : s * (1 + N * |η|) ≤ 3 * K ^ 2 := by
  have h1 : N * |η| ≤ 2 * K := by
    rw [le_div_iff₀ hN] at hη; linarith
  have h2 : 1 + N * |η| ≤ 3 * K := by linarith
  calc s * (1 + N * |η|) ≤ K * (3 * K) :=
        mul_le_mul hs h2 (by positivity) (by linarith)
    _ = 3 * K ^ 2 := by ring

/-- Minor arcs: `s ≤ R/q`, `|η| ≤ 1/(q s R)` (`R = √N`, `R² = N`) give `s(1+N|η|) ≤ 2R/q`. -/
theorem size_minor (s q R N η : ℝ) (hs0 : 0 < s) (hq : 0 < q) (hR : 0 < R) (hRN : R ^ 2 = N)
    (hs : s ≤ R / q) (hη : |η| ≤ 1 / (q * s * R)) : s * (1 + N * |η|) ≤ 2 * R / q := by
  have hN0 : 0 ≤ N := by rw [← hRN]; positivity
  have h1 : s * (N * |η|) ≤ R / q := by
    calc s * (N * |η|) ≤ s * (N * (1 / (q * s * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hN0) hs0.le
      _ = R / q := by rw [← hRN]; field_simp
  calc s * (1 + N * |η|) = s + s * (N * |η|) := by ring
    _ ≤ R / q + R / q := add_le_add hs h1
    _ = 2 * R / q := by ring

/-- `q²s ≤ N` on the minor arcs (`s ≤ R/q`, `q ≤ R`, `R² = N`). -/
theorem modulus_minor (s q R N : ℝ) (hq : 0 < q) (hqR : q ≤ R) (hR : 0 < R) (hRN : R ^ 2 = N)
    (hs : s ≤ R / q) : q ^ 2 * s ≤ N := by
  have : q ^ 2 * s ≤ q ^ 2 * (R / q) := mul_le_mul_of_nonneg_left hs (by positivity)
  calc q ^ 2 * s ≤ q ^ 2 * (R / q) := this
    _ = q * R := by field_simp
    _ ≤ R * R := mul_le_mul_of_nonneg_right hqR hR.le
    _ = N := by rw [← hRN]; ring

/-- `q²s ≤ N` on the major arcs (`s ≤ K`, `K⁴q² = N`, `q ≤ R`, `R² = N`, `K ≥ 1`). -/
theorem modulus_major (s q K N R : ℝ) (hq : 0 < q) (hK : 1 ≤ K) (hK4 : K ^ 4 * q ^ 2 = N)
    (hs : s ≤ K) (hRN : R ^ 2 = N) (hR : 0 < R) : q ^ 2 * s ≤ N := by
  -- q²s ≤ q²K and (q²K)² = q⁴K² ≤ q⁴K⁴ = N q² ≤ ... use K ≤ K⁴ and q ≤ R
  have hq1 : q ^ 2 * K ≤ N := by
    have hK4' : K ≤ K ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hK 3]
    have : q ^ 2 * K ≤ q ^ 2 * K ^ 4 := mul_le_mul_of_nonneg_left hK4' (by positivity)
    linarith
  calc q ^ 2 * s ≤ q ^ 2 * K := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ N := hq1

end DigitSums.H1.Q13206.ArcBookkeeping
