import Mathlib

/-!
# D6 (`long_progressions.tex`) — Sections 3–6 & Appendix A.2 Elementary / Algebraic / Combinatorial Formalization

Formalizes the open elementary, algebraic, combinatorial, and logical components of
D6 (`long_progressions.tex`, task L016), complementary to `D6Phase1.lean` and `KAPMarkov.lean`:

1. §3.2 (`lem:P`):
   - `doubling_lemma_lemP` & `doubling_lemma_lemP_rat`: doubling lemma finding `d ∈ [3r, 3r + n)`
     with `‖(2^d - 1) y‖ ≥ 1/8`.
   - `cos_pi_div_eight_bound`: `cos(π/8) ≤ exp(-1/13)`.
   - `involution_orbit_cos_bound`: `(ℤ/2ℤ)^G` involution-orbit average bound `≤ cos(π/8)^G`.
   - `chernoff_lower_tail_half`: Bernoulli(`p₀`) lower tail `Pr(G ≤ K p₀ / 2) ≤ exp(-K p₀ / 8)`.
2. §4.4 (`lem:F`):
   - `toggle_gen_dist_lower`: toggle-generation distance lower bound `≥ (∑ ‖γ_j‖²)^{1/2} / (2√m)`.
   - `toggle_slot_contraction`: single-slot contraction `1 - p₁(1 - |cos(πy)|) ≤ exp(-2 p₁ ‖y‖²)`.
3. §5 (`lem:C`(ii)):
   - `pigeonhole_reduced_residue_class`: pigeonhole over `(ℤ/Wℤ)^×` giving a reduced residue class
     containing at least `|S| / φ(W)` elements.
4. §6 (`lem:relsz-eps`):
   - `fixed_error_relsz_from_asymp`: deduction of fixed-error relative Szemerédi from the
     asymptotic sequence form by contradiction.
5. §6 (`prop:GY-fixedw`):
   - `gy_euler_factor_identity` & `gy_euler_factor_bound`: exact algebraic Euler-factor difference
     identity and `8 / p²` modulus bound.
   - `gy_euler_tail_bound` & `gy_euler_tail_bound_primes`: finite Euler-product tail bound
     `‖∏ z_p - 1‖ ≤ 2^(2m+3) / w`.
6. Appendix A.2 (`pvu3-eq:U3unit`):
   - `u3_unit_indicator_norm_int` & `u3_unit_indicator_norm`: exact unnormalized `U³` indicator
     identity `H + ∑_{m=1}^{H-1} (H - m)(4m² + 2) = (1/3) H⁴ + (2/3) H² ∈ [(1/3) H⁴, H⁴]`.
-/

namespace DigitSums.D6Section36

open scoped BigOperators
open Complex Real Finset

/-! ## Helper definitions: distance to nearest integer, additive character, and product monotonicity -/

/-- Distance from a real number to the nearest integer: `‖x‖_{ℝ/ℤ} = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hft (hfa.trans hfga)

lemma one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := prod_le_prod_real s (fun _ => (1 : ℝ)) f (fun _ _ => by norm_num) hf
  simpa using h

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  unfold distInt
  exact abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases hk : round x = k
  · rw [hk]
  · have hne : round x - k ≠ 0 := sub_ne_zero.mpr hk
    have hge1_int : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
    have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by exact_mod_cast hge1_int
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-(round x))
    rw [Int.cast_neg] at h
    have heq : -x - -(round x : ℝ) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-(round (-x)))
    rw [Int.cast_neg] at h
    have heq : x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  have h := distInt_le_abs_sub_int (x - y) (round x - round y)
  rw [Int.cast_sub] at h
  have heq : x - y - ((round x : ℝ) - (round y : ℝ)) = (x - round x) - (y - round y) := by ring
  rw [heq] at h
  exact h.trans (abs_sub _ _)

lemma distInt_double_of_lt_quarter {u : ℝ} (hu : distInt u < 1 / 4) :
    distInt (2 * u) = 2 * distInt u := by
  have hle : distInt (2 * u) ≤ 2 * distInt u := by
    have h := distInt_le_abs_sub_int (2 * u) (2 * round u)
    rw [Int.cast_mul, Int.cast_ofNat] at h
    have heq : 2 * u - 2 * (round u : ℝ) = 2 * (u - round u) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hge : 2 * distInt u ≤ distInt (2 * u) := by
    set k : ℤ := round (2 * u)
    set m : ℤ := round u
    have hu' : |u - (m : ℝ)| < 1 / 4 := hu
    have h1 : |2 * u - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (2 * u)
    have h2 : |2 * u - (2 * m : ℝ)| < 1 / 2 := by
      have heq : 2 * u - (2 * m : ℝ) = 2 * (u - m) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hkm : |(k : ℝ) - (2 * m : ℝ)| < 1 := by
      have heq : (k : ℝ) - (2 * m : ℝ) = (2 * u - (2 * m : ℝ)) - (2 * u - (k : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub (2 * u - (2 * m : ℝ)) (2 * u - (k : ℝ)), h1, h2]
    have hk_eq : k = 2 * m := by
      have hcast : ((k - 2 * m : ℤ) : ℝ) = (k : ℝ) - (2 * m : ℝ) := by push_cast; ring
      rw [← hcast, ← Int.cast_abs] at hkm
      have habs : |k - 2 * m| < 1 := by exact_mod_cast hkm
      rw [abs_lt] at habs
      omega
    unfold distInt
    change 2 * |u - (m : ℝ)| ≤ |2 * u - (k : ℝ)|
    rw [hk_eq, Int.cast_mul, Int.cast_ofNat]
    have heq : 2 * u - 2 * (m : ℝ) = 2 * (u - (m : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_antisymm hle hge

lemma distInt_pow_two_mul {z : ℝ} {k : ℕ}
    (h : ∀ j < k, distInt ((2 : ℝ) ^ j * z) < 1 / 4) :
    distInt ((2 : ℝ) ^ k * z) = (2 : ℝ) ^ k * distInt z := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : distInt ((2 : ℝ) ^ m * z) = (2 : ℝ) ^ m * distInt z :=
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hlt : distInt ((2 : ℝ) ^ m * z) < 1 / 4 := h m (Nat.lt_succ_self m)
    have hstep := distInt_double_of_lt_quarter hlt
    have heq : 2 * ((2 : ℝ) ^ m * z) = (2 : ℝ) ^ (m + 1) * z := by ring
    rw [heq] at hstep
    rw [hstep, hm]
    ring

/-! ## Section 1: §3.2 (`lem:P`) — Doubling lemma, cosine bound, involution average, Chernoff -/

/-- §3.2 (`lem:P`), doubling lemma (general form):
If `b ≤ 2^n` with `n ≥ 2` and `distInt (2^(3r) * y) ≥ 1 / b`, then there exists
`d ∈ [3r, 3r + n)` such that `distInt ((2^d - 1) * y) ≥ 1 / 8`. -/
theorem doubling_lemma_lemP {b n r : ℕ} {y : ℝ}
    (hb : 1 ≤ b) (hn : 2 ≤ n) (hbn : b ≤ 2 ^ n)
    (hy : 1 / (b : ℝ) ≤ distInt ((2 : ℝ) ^ (3 * r) * y)) :
    ∃ d : ℕ, 3 * r ≤ d ∧ d < 3 * r + n ∧
      (1 : ℝ) / 8 ≤ distInt (((2 : ℝ) ^ d - 1) * y) := by
  by_contra hcon
  push Not at hcon
  set z : ℝ := (2 : ℝ) ^ (3 * r) * y
  have hsmall : ∀ j < n - 1, distInt ((2 : ℝ) ^ j * z) < 1 / 4 := by
    intro j hj
    have hd1 : 3 * r + j < 3 * r + n := by omega
    have hd2 : 3 * r + j + 1 < 3 * r + n := by omega
    have h1 := hcon (3 * r + j) (by omega) hd1
    have h2 := hcon (3 * r + j + 1) (by omega) hd2
    have hdiff : ((2 : ℝ) ^ j) * z =
        (((2 : ℝ) ^ (3 * r + j + 1) - 1) * y) - (((2 : ℝ) ^ (3 * r + j) - 1) * y) := by
      simp only [z]
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hdiff]
    calc distInt ((((2 : ℝ) ^ (3 * r + j + 1) - 1) * y) - (((2 : ℝ) ^ (3 * r + j) - 1) * y))
        ≤ distInt (((2 : ℝ) ^ (3 * r + j + 1) - 1) * y) +
          distInt (((2 : ℝ) ^ (3 * r + j) - 1) * y) := distInt_sub_le _ _
      _ < 1 / 8 + 1 / 8 := add_lt_add h2 h1
      _ = 1 / 4 := by norm_num
  have hpow : distInt ((2 : ℝ) ^ (n - 2) * z) = (2 : ℝ) ^ (n - 2) * distInt z :=
    distInt_pow_two_mul (fun j hj => hsmall j (by omega))
  have hlt : distInt ((2 : ℝ) ^ (n - 2) * z) < 1 / 4 := hsmall (n - 2) (by omega)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbnR : (b : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hbn
  have hpow_ge : (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (n - 2) * distInt z := by
    have h2n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have h1 : (2 : ℝ) ^ (n - 2) / (b : ℝ) ≥ 1 / 4 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hbpos]
      nlinarith
    calc (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (n - 2) / (b : ℝ) := h1
      _ = (2 : ℝ) ^ (n - 2) * (1 / (b : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (n - 2) * distInt z :=
          mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- §3.2 (`lem:P`), doubling lemma (rational form for odd `b ≥ 3` and `b ∤ a`):
If `b ≥ 3` is odd, `b ≤ 2^n` with `n ≥ 2`, and `b ∤ a`, then `∃ d ∈ [3r, 3r + n)` with
`distInt ((2^d - 1) * (a / b)) ≥ 1 / 8`. -/
theorem doubling_lemma_lemP_rat {b n r : ℕ} {a : ℤ}
    (hb3 : 3 ≤ b) (hbodd : Odd b) (hn : 2 ≤ n) (hbn : b ≤ 2 ^ n)
    (hndvd : ¬ ((b : ℤ) ∣ a)) :
    ∃ d : ℕ, 3 * r ≤ d ∧ d < 3 * r + n ∧
      (1 : ℝ) / 8 ≤ distInt (((2 : ℝ) ^ d - 1) * ((a : ℝ) / (b : ℝ))) := by
  apply doubling_lemma_lemP (by omega) hn hbn
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcop : IsCoprime ((2 : ℤ) ^ (3 * r)) (b : ℤ) := by
    have h2b : Nat.Coprime (2 ^ (3 * r)) b :=
      Nat.Coprime.pow_left (3 * r) (Nat.coprime_two_left.mpr hbodd)
    exact_mod_cast h2b.isCoprime
  have hndvd' : ¬ ((b : ℤ) ∣ (2 : ℤ) ^ (3 * r) * a) := by
    intro hdvd
    exact hndvd (hcop.symm.dvd_of_dvd_mul_left hdvd)
  set k : ℤ := round ((2 : ℝ) ^ (3 * r) * ((a : ℝ) / (b : ℝ)))
  have hne : (2 : ℤ) ^ (3 * r) * a - k * (b : ℤ) ≠ 0 := by
    intro h0
    apply hndvd'
    exact ⟨k, by linarith⟩
  have habs_int : (1 : ℤ) ≤ |(2 : ℤ) ^ (3 * r) * a - k * (b : ℤ)| :=
    Int.one_le_abs hne
  have habs_real : (1 : ℝ) ≤ |(2 : ℝ) ^ (3 * r) * (a : ℝ) - (k : ℝ) * (b : ℝ)| := by
    exact_mod_cast habs_int
  unfold distInt
  change 1 / (b : ℝ) ≤ |(2 : ℝ) ^ (3 * r) * ((a : ℝ) / (b : ℝ)) - (k : ℝ)|
  have heq : (2 : ℝ) ^ (3 * r) * ((a : ℝ) / (b : ℝ)) - (k : ℝ) =
      ((2 : ℝ) ^ (3 * r) * (a : ℝ) - (k : ℝ) * (b : ℝ)) / (b : ℝ) := by
    field_simp [hbpos.ne']
  rw [heq, abs_div, abs_of_pos hbpos]
  exact div_le_div_of_nonneg_right habs_real hbpos.le

/-- §3.2 (`lem:P`): numerical cosine-to-exponential bound `cos(π/8) ≤ exp(-1/13)`. -/
theorem cos_pi_div_eight_bound : Real.cos (Real.pi / 8) ≤ Real.exp (-1 / 13) := by
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp_half : (25 : ℝ) / 26 ≤ Real.exp (-1 / 26) := by
    have h := Real.add_one_le_exp (-1 / 26 : ℝ)
    linarith
  have hexp_lb : ((25 : ℝ) / 26) ^ 2 ≤ Real.exp (-1 / 13) := by
    have hmul : Real.exp (-1 / 26) * Real.exp (-1 / 26) = Real.exp (-1 / 13) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-1 / 26)]
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.sqrt 2 / 2) / 2 := by
    have h := Real.cos_sq (Real.pi / 8)
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h2, Real.cos_pi_div_four] at h
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsq : Real.cos (Real.pi / 8) ^ 2 ≤ (((25 : ℝ) / 26) ^ 2) ^ 2 := by
    rw [hcos_sq]
    nlinarith
  have h1 : Real.cos (Real.pi / 8) ≤ ((25 : ℝ) / 26) ^ 2 := by nlinarith
  exact h1.trans hexp_lb

lemma norm_one_add_ee (t : ℝ) : ‖(1 : ℂ) + ee t‖ = 2 * |Real.cos (Real.pi * t)| := by
  unfold ee
  have hfactor : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
         Complex.exp (Real.pi * Complex.I * (t : ℂ))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (t : ℂ) + -(Real.pi * Complex.I * (t : ℂ)) = 0 := by ring
    have h2 : Real.pi * Complex.I * (t : ℂ) + Real.pi * Complex.I * (t : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) := by ring
    rw [h0, Complex.exp_zero, h2]
  rw [hfactor, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hcos : Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
    have h1 : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hunit, one_mul, hcos, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma abs_cos_pi_eq_cos_pi_distInt (t : ℝ) :
    |Real.cos (Real.pi * t)| = Real.cos (Real.pi * distInt t) := by
  unfold distInt
  have h1 : Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * |t - round t|) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, abs_nonneg (t - round t)],
       by nlinarith [Real.pi_pos, hle]⟩
  cases abs_cases (t - (round t : ℝ)) with
  | inl hpos =>
    rw [← hpos.1, abs_of_nonneg hcos_nonneg, abs_abs]
  | inr hneg =>
    have h3 : Real.pi * (t - round t) = -(Real.pi * |t - round t|) := by
      rw [hneg.1]; ring
    rw [h3, Real.cos_neg, abs_of_nonneg hcos_nonneg]

lemma abs_cos_pi_le_cos_pi_div_eight {t : ℝ} (ht : (1 : ℝ) / 8 ≤ distInt t) :
    |Real.cos (Real.pi * t)| ≤ Real.cos (Real.pi / 8) := by
  rw [abs_cos_pi_eq_cos_pi_distInt]
  have hle : distInt t ≤ 1 / 2 := distInt_le_half t
  have hanti := Real.strictAntiOn_cos.antitoneOn
  have hmem1 : Real.pi / 8 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem2 : Real.pi * distInt t ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by nlinarith [Real.pi_pos, distInt_nonneg t], by nlinarith [Real.pi_pos, hle]⟩
  exact hanti hmem1 hmem2 (by nlinarith [Real.pi_pos, ht])

lemma sum_bool_ee_eq_prod {G : ℕ} (δ : Fin G → ℝ) :
    (∑ ε : Fin G → Bool, ee (∑ i : Fin G, if ε i then δ i else 0)) =
      ∏ i : Fin G, ((1 : ℂ) + ee (δ i)) := by
  have hterm : ∀ ε : Fin G → Bool,
      ee (∑ i : Fin G, if ε i then δ i else 0) =
        ∏ i : Fin G, (if ε i then ee (δ i) else (1 : ℂ)) := by
    intro ε
    unfold ee
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases ε i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin G) (b : Bool) => if b then ee (δ i) else (1 : ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]

/-- §3.2 (`lem:P`): averaging `e(φ + ∑ ε_i δ_i)` over the involution orbit `(ℤ/2ℤ)^G`
gives modulus `∏ |cos(π δ_i)|`, which is `≤ cos(π/8)^G` whenever every `‖δ_i‖ ≥ 1/8`. -/
theorem involution_orbit_cos_bound {G : ℕ} (φ : ℝ) (δ : Fin G → ℝ)
    (hδ : ∀ i : Fin G, (1 : ℝ) / 8 ≤ distInt (δ i)) :
    ‖((1 : ℂ) / (2 : ℂ) ^ G) *
      ∑ ε : Fin G → Bool, ee (φ + ∑ i : Fin G, if ε i then δ i else 0)‖ ≤
      Real.cos (Real.pi / 8) ^ G := by
  have hfactor :
      (∑ ε : Fin G → Bool, ee (φ + ∑ i : Fin G, if ε i then δ i else 0)) =
        ee φ * ∏ i : Fin G, ((1 : ℂ) + ee (δ i)) := by
    have hsplit : ∀ ε : Fin G → Bool,
        ee (φ + ∑ i : Fin G, if ε i then δ i else 0) =
          ee φ * ee (∑ i : Fin G, if ε i then δ i else 0) := by
      intro ε
      unfold ee
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    simp_rw [hsplit, ← Finset.mul_sum, sum_bool_ee_eq_prod]
  rw [hfactor, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat, norm_mul]
  have hee_unit : ‖ee φ‖ = 1 := by
    unfold ee
    have heq : 2 * Real.pi * Complex.I * (φ : ℂ) = ((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hee_unit, one_mul, norm_prod]
  simp_rw [norm_one_add_ee]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
  rw [one_div, inv_mul_cancel_left₀ h2pos.ne']
  calc ∏ i : Fin G, |Real.cos (Real.pi * δ i)|
      ≤ ∏ _i : Fin G, Real.cos (Real.pi / 8) :=
        prod_le_prod_real Finset.univ _ _ (fun i _ => abs_nonneg _)
          (fun i _ => abs_cos_pi_le_cos_pi_div_eight (hδ i))
    _ = Real.cos (Real.pi / 8) ^ G := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- §3.2 (`lem:P`): elementary Chernoff lower-tail bound for `K` i.i.d. Bernoulli(`p`) trials:
`Pr(G ≤ K p / 2) ≤ exp(-K p / 8)` for `0 ≤ p ≤ 1`. -/
theorem chernoff_lower_tail_half (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin K → Bool =>
        ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ) ≤ (K : ℝ) * p / 2),
      (∏ i : Fin K, if s i then p else 1 - p) ≤
    Real.exp (-(K : ℝ) * p / 8) := by
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 5 / 8 := by
    have h8 : (9 : ℝ) / 8 ≤ Real.exp (1 / 8 : ℝ) := by
      have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
    have h4 : ((9 : ℝ) / 8) ^ 4 ≤ Real.exp (1 / 2 : ℝ) := by
      have heq : Real.exp (1 / 8 : ℝ) ^ 4 = Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [← heq]
      exact pow_le_pow_left₀ (by norm_num) h8 4
    have h58 : (8 : ℝ) / 5 ≤ Real.exp (1 / 2 : ℝ) := le_trans (by norm_num) h4
    have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [hinv]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hmgf : p * Real.exp (-1 / 2 : ℝ) + (1 - p) ≤ Real.exp (-(3 / 8 : ℝ) * p) := by
    have h1 : p * Real.exp (-1 / 2 : ℝ) + (1 - p) ≤ 1 - (3 / 8 : ℝ) * p := by nlinarith
    have h2 : 1 - (3 / 8 : ℝ) * p ≤ Real.exp (-(3 / 8 : ℝ) * p) := by
      have := Real.add_one_le_exp (-(3 / 8 : ℝ) * p); linarith
    exact h1.trans h2
  set S := Finset.univ.filter (fun s : Fin K → Bool =>
      ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ) ≤ (K : ℝ) * p / 2)
  have hmarkov1 :
      ∑ s ∈ S, (∏ i : Fin K, if s i then p else 1 - p) ≤
        ∑ s ∈ S,
          Real.exp ((K : ℝ) * p / 4) *
            (Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
              (∏ i : Fin K, if s i then p else 1 - p)) := by
    apply Finset.sum_le_sum
    intro s hs
    have hcard : ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ) ≤
        (K : ℝ) * p / 2 := (Finset.mem_filter.mp hs).2
    have hprod_nn : 0 ≤ ∏ i : Fin K, if s i then p else 1 - p :=
      Finset.prod_nonneg (fun i _ => by cases s i <;> simp <;> linarith)
    have hge1 : 1 ≤ Real.exp ((K : ℝ) * p / 4) *
        Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc (∏ i : Fin K, if s i then p else 1 - p)
        = 1 * (∏ i : Fin K, if s i then p else 1 - p) := (one_mul _).symm
      _ ≤ (Real.exp ((K : ℝ) * p / 4) *
            Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ))) *
            (∏ i : Fin K, if s i then p else 1 - p) :=
          mul_le_mul_of_nonneg_right hge1 hprod_nn
      _ = Real.exp ((K : ℝ) * p / 4) *
            (Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
              (∏ i : Fin K, if s i then p else 1 - p)) := by ring
  have hmarkov2 :
      ∑ s ∈ S,
        Real.exp ((K : ℝ) * p / 4) *
          (Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
            (∏ i : Fin K, if s i then p else 1 - p)) ≤
      Real.exp ((K : ℝ) * p / 4) *
        ∑ s : Fin K → Bool,
          Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
            (∏ i : Fin K, if s i then p else 1 - p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro s _ _
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg (fun i _ => by cases s i <;> simp <;> linarith)))
  have hmarkov := hmarkov1.trans hmarkov2
  have hfactor :
      (∑ s : Fin K → Bool,
        Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
          (∏ i : Fin K, if s i then p else 1 - p)) =
        (p * Real.exp (-1 / 2 : ℝ) + (1 - p)) ^ K := by
    have hterm : ∀ s : Fin K → Bool,
        Real.exp (-(1 / 2 : ℝ) * ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ)) *
          (∏ i : Fin K, if s i then p else 1 - p) =
        ∏ i : Fin K, (if s i then p * Real.exp (-1 / 2 : ℝ) else 1 - p) := by
      intro s
      have hcard_sum : ((Finset.univ.filter (fun i : Fin K => s i = true)).card : ℝ) =
          ∑ i : Fin K, (if s i then (1 : ℝ) else 0) := by
        simp [Finset.sum_boole]
      rw [hcard_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases s i
      · simp
      · simp [mul_comm, neg_div]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) =>
      if b then p * Real.exp (-1 / 2 : ℝ) else 1 - p)]
    simp [Finset.prod_const, add_comm]
  rw [hfactor] at hmarkov
  have hpow_le : (p * Real.exp (-1 / 2 : ℝ) + (1 - p)) ^ K ≤ Real.exp (-(3 / 8 : ℝ) * (K : ℝ) * p) := by
    have hnn : 0 ≤ p * Real.exp (-1 / 2 : ℝ) + (1 - p) := by
      nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
    calc (p * Real.exp (-1 / 2 : ℝ) + (1 - p)) ^ K
        ≤ (Real.exp (-(3 / 8 : ℝ) * p)) ^ K := pow_le_pow_left₀ hnn hmgf K
      _ = Real.exp ((K : ℝ) * (-(3 / 8 : ℝ) * p)) := by rw [Real.exp_natCast_mul]
      _ = Real.exp (-(3 / 8 : ℝ) * (K : ℝ) * p) := by congr 1; ring
  calc ∑ s ∈ S, (∏ i : Fin K, if s i then p else 1 - p)
      ≤ Real.exp ((K : ℝ) * p / 4) * (p * Real.exp (-1 / 2 : ℝ) + (1 - p)) ^ K := hmarkov
    _ ≤ Real.exp ((K : ℝ) * p / 4) * Real.exp (-(3 / 8 : ℝ) * (K : ℝ) * p) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = Real.exp (-(K : ℝ) * p / 8) := by rw [← Real.exp_add]; congr 1; ring

/-! ## Section 2: §4.4 (`lem:F`) — Toggle generation & single-slot contraction -/

/-- §4.4 (`lem:F`), toggle-generation distance bound:
If `δ : Fin q → Fin m → ℤ` has the property that every coordinate `j : Fin m` is toggled by `±1`
between some pair of indices `i₁, i₂ : Fin q` (with all other coordinates fixed), then for any
`γ : Fin m → ℝ`, there exists `i : Fin q` with
`distInt (∑ j, γ j * δ i j) ≥ (∑ j, distInt (γ j)^2)^(1/2) / (2 √m)`. -/
theorem toggle_gen_dist_lower {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (δ : Fin q → Fin m → ℤ) (γ : Fin m → ℝ)
    (htog : ∀ j : Fin m, ∃ i₁ i₂ : Fin q, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ k : Fin m, δ i₂ k - δ i₁ k = if k = j then s else 0) :
    ∃ i : Fin q,
      Real.sqrt (∑ j : Fin m, (distInt (γ j)) ^ 2) / (2 * Real.sqrt (m : ℝ)) ≤
        distInt (∑ j : Fin m, γ j * (δ i j : ℝ)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin q => distInt (∑ j : Fin m, γ j * (δ i j : ℝ))) Finset.univ_nonempty
  set M : ℝ := distInt (∑ j : Fin m, γ j * (δ i₀ j : ℝ))
  have hM_nn : 0 ≤ M := distInt_nonneg _
  have hcoord : ∀ j : Fin m, distInt (γ j) ≤ 2 * M := by
    intro j
    obtain ⟨i₁, i₂, s, hs, hdiff⟩ := htog j
    have hsum : (∑ k : Fin m, γ k * (δ i₂ k : ℝ)) - (∑ k : Fin m, γ k * (δ i₁ k : ℝ)) =
        (s : ℝ) * γ j := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin m, γ k * (δ i₂ k : ℝ) - γ k * (δ i₁ k : ℝ) =
          if k = j then (s : ℝ) * γ j else 0 := by
        intro k
        have hk : (δ i₂ k : ℝ) - (δ i₁ k : ℝ) = ((if k = j then s else 0 : ℤ) : ℝ) := by
          exact_mod_cast hdiff k
        rw [← mul_sub, hk]
        split_ifs with hkj
        · subst hkj; ring
        · simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hdist_s : distInt ((s : ℝ) * γ j) = distInt (γ j) := by
      rcases hs with rfl | rfl
      · simp
      · simp [distInt_neg]
    calc distInt (γ j)
        = distInt ((s : ℝ) * γ j) := hdist_s.symm
      _ = distInt ((∑ k : Fin m, γ k * (δ i₂ k : ℝ)) - (∑ k : Fin m, γ k * (δ i₁ k : ℝ))) := by
          rw [hsum]
      _ ≤ distInt (∑ k : Fin m, γ k * (δ i₂ k : ℝ)) +
          distInt (∑ k : Fin m, γ k * (δ i₁ k : ℝ)) := distInt_sub_le _ _
      _ ≤ M + M := add_le_add (hi₀ i₂ (Finset.mem_univ _)) (hi₀ i₁ (Finset.mem_univ _))
      _ = 2 * M := by ring
  have hsum_sq : ∑ j : Fin m, (distInt (γ j)) ^ 2 ≤ (m : ℝ) * (2 * M) ^ 2 := by
    calc ∑ j : Fin m, (distInt (γ j)) ^ 2
        ≤ ∑ _j : Fin m, (2 * M) ^ 2 :=
          Finset.sum_le_sum (fun j _ =>
            sq_le_sq' (by linarith [distInt_nonneg (γ j), hM_nn]) (hcoord j))
      _ = (m : ℝ) * (2 * M) ^ 2 := by simp
  refine ⟨i₀, ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hden_pos : 0 < 2 * Real.sqrt (m : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  calc Real.sqrt (∑ j : Fin m, (distInt (γ j)) ^ 2)
      ≤ Real.sqrt ((m : ℝ) * (2 * M) ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt (m : ℝ) * Real.sqrt ((2 * M) ^ 2) := Real.sqrt_mul hmpos.le _
    _ = Real.sqrt (m : ℝ) * (2 * M) := by rw [Real.sqrt_sq (by linarith)]
    _ = M * (2 * Real.sqrt (m : ℝ)) := by ring

/-- §4.4 (`lem:F`), single-slot contraction:
`1 - p₁ (1 - |cos(π y)|) ≤ exp(-2 p₁ ‖y‖²)` for `0 ≤ p₁`. -/
theorem toggle_slot_contraction {p₁ : ℝ} (hp0 : 0 ≤ p₁) (y : ℝ) :
    1 - p₁ * (1 - |Real.cos (Real.pi * y)|) ≤ Real.exp (-2 * p₁ * (distInt y) ^ 2) := by
  have hcos : 2 * (distInt y) ^ 2 ≤ 1 - |Real.cos (Real.pi * y)| := by
    rw [abs_cos_pi_eq_cos_pi_distInt]
    set t := distInt y
    have ht0 : 0 ≤ t := distInt_nonneg y
    have ht_half : t ≤ 1 / 2 := distInt_le_half y
    have hsin : t ≤ Real.sin (Real.pi * t / 2) := by
      have harg0 : 0 ≤ Real.pi * t / 2 := by nlinarith [Real.pi_pos]
      have harg_le : Real.pi * t / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hjordan := Real.mul_le_sin harg0 harg_le
      have hsimp : 2 / Real.pi * (Real.pi * t / 2) = t := by field_simp [Real.pi_pos.ne']
      rwa [hsimp] at hjordan
    have hdouble : 1 - Real.cos (Real.pi * t) = 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * t / 2)
      have h2 : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
      linarith
    rw [hdouble]
    nlinarith [sq_le_sq' (by linarith) hsin]
  have h1 : 1 - p₁ * (1 - |Real.cos (Real.pi * y)|) ≤ 1 - 2 * p₁ * (distInt y) ^ 2 := by
    nlinarith
  have h2 : 1 - 2 * p₁ * (distInt y) ^ 2 ≤ Real.exp (-2 * p₁ * (distInt y) ^ 2) := by
    have := Real.add_one_le_exp (-2 * p₁ * (distInt y) ^ 2)
    linarith
  exact h1.trans h2

/-! ## Section 3: §5 (`lem:C`(ii)) — Pigeonhole over reduced residue classes mod `W` -/

lemma coprime_mod_left {p W : ℕ} (h : Nat.Coprime p W) : Nat.Coprime (p % W) W := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  exact h

/-- §5 (`lem:C`(ii)): any finite set `S` of naturals coprime to `W ≥ 1` has a reduced residue class
`b mod W` (`b < W`, `Coprime b W`) containing at least `|S| / φ(W)` elements. -/
theorem pigeonhole_reduced_residue_class {W : ℕ} (hW : 1 ≤ W) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Coprime p W) :
    ∃ b < W, Nat.Coprime b W ∧
      S.card ≤ Nat.totient W * (S.filter (fun p => p % W = b)).card := by
  set R : Finset ℕ := (Finset.range W).filter (fun b => Nat.Coprime b W)
  have hR_card : R.card = Nat.totient W := by
    simp only [R, Nat.totient_eq_card_coprime]
    congr 1
    ext b
    simp [Nat.coprime_comm]
  have hR_nonempty : R.Nonempty := by
    refine ⟨1 % W, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 (by omega)), ?_⟩⟩
    exact coprime_mod_left (Nat.coprime_one_left W)
  have hmaps : ∀ p ∈ S, p % W ∈ R := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), ?_⟩
    exact coprime_mod_left (hS p hp)
  have hsum : S.card = ∑ b ∈ R, (S.filter (fun p => p % W = b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
  obtain ⟨b, hbR, hbmax⟩ := Finset.exists_max_image R
    (fun b => (S.filter (fun p => p % W = b)).card) hR_nonempty
  have hle : S.card ≤ R.card * (S.filter (fun p => p % W = b)).card := by
    rw [hsum]
    calc ∑ x ∈ R, (S.filter (fun p => p % W = x)).card
        ≤ ∑ _x ∈ R, (S.filter (fun p => p % W = b)).card :=
          Finset.sum_le_sum (fun x hx => hbmax x hx)
      _ = R.card * (S.filter (fun p => p % W = b)).card := by simp
  rw [hR_card] at hle
  have hb_mem := Finset.mem_filter.mp hbR
  exact ⟨b, Finset.mem_range.mp hb_mem.1, hb_mem.2, hle⟩

/-! ## Section 4: §6 (`lem:relsz-eps`) — Fixed-error relative Szemerédi from asymptotic form -/

/-- §6 (`lem:relsz-eps`): abstract deduction of the fixed-error relative Szemerédi theorem
from the asymptotic (sequence-of-primes) form by contradiction. -/
theorem fixed_error_relsz_from_asymp
    {α : ℕ → Type*} (K : ℕ) (c : ℝ)
    (LFC : ∀ N : ℕ, ℝ → α N → Prop)
    (hmono : ∀ N ε₁ ε₂ x, ε₁ ≤ ε₂ → LFC N ε₁ x → LFC N ε₂ x)
    (AP : ∀ N : ℕ, α N → ℝ)
    (hAsymp : ∀ (N : ℕ → ℕ) (x : ∀ n, α (N n)),
      StrictMono N → (∀ n, Nat.Prime (N n)) →
      (∀ ε > 0, ∀ᶠ n in Filter.atTop, LFC (N n) ε (x n)) →
      ∀ᶠ n in Filter.atTop, c / 2 ≤ AP (N n) (x n)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, K < N₀ ∧
      ∀ N ≥ N₀, Nat.Prime N → ∀ x : α N, LFC N ε₀ x → c / 2 ≤ AP N x := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ (n M : ℕ), ∃ p : Σ N : ℕ, α N,
      M < p.1 ∧ Nat.Prime p.1 ∧ LFC p.1 (1 / ((n : ℝ) + 1)) p.2 ∧ AP p.1 p.2 < c / 2 := by
    intro n M
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨N, hNge, hNprime, x, hLFC, hAP⟩ :=
      hcon (1 / ((n : ℝ) + 1)) hpos (max (K + 1) (M + 1)) (by omega)
    exact ⟨⟨N, x⟩, by dsimp only; omega, hNprime, hLFC, hAP⟩
  let build : ℕ → Σ N : ℕ, α N :=
    Nat.rec (hstep 0 0).choose (fun n prev => (hstep (n + 1) prev.1).choose)
  have hbuild_spec : ∀ n : ℕ,
      Nat.Prime (build n).1 ∧
      LFC (build n).1 (1 / ((n : ℝ) + 1)) (build n).2 ∧
      AP (build n).1 (build n).2 < c / 2 := by
    intro n
    cases n with
    | zero =>
      have h := (hstep 0 0).choose_spec
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    | succ m =>
      have h := (hstep (m + 1) (build m).1).choose_spec
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hstrict : StrictMono (fun n => (build n).1) := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    exact (hstep (n + 1) (build n).1).choose_spec.1
  have hLFC_ev : ∀ ε > 0, ∀ᶠ n in Filter.atTop, LFC (build n).1 ε (build n).2 := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨M, fun n hn => ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hnM : (M : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at h1
      linarith
    exact hmono _ _ _ _ hle (hbuild_spec n).2.1
  have hAP_ev := hAsymp (fun n => (build n).1) (fun n => (build n).2)
    hstrict (fun n => (hbuild_spec n).1) hLFC_ev
  rw [Filter.eventually_atTop] at hAP_ev
  obtain ⟨n₀, hn₀⟩ := hAP_ev
  linarith [hn₀ n₀ le_rfl, (hbuild_spec n₀).2.2]

/-! ## Section 5: §6 (`prop:GY-fixedw`) — Euler-product factor identity & tail bound -/

/-- §6 (`prop:GY-fixedw`), algebraic Euler-factor difference identity:
`(1 - a/p)(1 - b/p)/(1 - ab/p) - (1 - (a + b - ab)/p) = ab(1 - a)(1 - b) / (p²(1 - ab/p))`. -/
theorem gy_euler_factor_identity (a b : ℂ) {p : ℝ} (hp : 2 ≤ p)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (1 - a / (p : ℂ)) * (1 - b / (p : ℂ)) / (1 - a * b / (p : ℂ)) -
      (1 - (a + b - a * b) / (p : ℂ)) =
    a * b * (1 - a) * (1 - b) / ((p : ℂ) ^ 2 * (1 - a * b / (p : ℂ))) := by
  have hp_ne : (p : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : p ≠ 0)
  have hden_ne : (1 : ℂ) - a * b / (p : ℂ) ≠ 0 := by
    intro h0
    have h1 : a * b / (p : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖a * b / (p : ℂ)‖ = 1 := by rw [h1, norm_one]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
    have hle : ‖a‖ * ‖b‖ / p ≤ 1 / 2 := by
      have : ‖a‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hpb_ne : (p : ℂ) - a * b ≠ 0 := by
    intro h0
    apply hden_ne
    have h1 : a * b = (p : ℂ) := (sub_eq_zero.mp h0).symm
    rw [h1, div_self hp_ne, sub_self]
  field_simp [hp_ne, hden_ne, hpb_ne]
  ring

/-- §6 (`prop:GY-fixedw`), Euler-factor remainder modulus bound:
for `p ≥ 2` and `‖a‖, ‖b‖ ≤ 1`, the Euler-factor error has norm `≤ 8 / p²`. -/
theorem gy_euler_factor_bound (a b : ℂ) {p : ℝ} (hp : 2 ≤ p)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(1 - a / (p : ℂ)) * (1 - b / (p : ℂ)) / (1 - a * b / (p : ℂ)) -
      (1 - (a + b - a * b) / (p : ℂ))‖ ≤ 8 / p ^ 2 := by
  rw [gy_euler_factor_identity a b hp ha hb, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1a : ‖(1 : ℂ) - a‖ ≤ 2 := by
    calc ‖(1 : ℂ) - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h1b : ‖(1 : ℂ) - b‖ ≤ 2 := by
    calc ‖(1 : ℂ) - b‖ ≤ ‖(1 : ℂ)‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - a * b / (p : ℂ)‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (a * b / (p : ℂ))
    rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hsub
    have hle : ‖a‖ * ‖b‖ / p ≤ 1 / 2 := by
      have : ‖a‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hnum : ‖a‖ * ‖b‖ * ‖(1 : ℂ) - a‖ * ‖(1 : ℂ) - b‖ ≤ 4 := by
    have hab : ‖a‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have h1ab : ‖(1 : ℂ) - a‖ * ‖(1 : ℂ) - b‖ ≤ 4 := by
      nlinarith [norm_nonneg ((1 : ℂ) - a), norm_nonneg ((1 : ℂ) - b)]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b),
      mul_nonneg (norm_nonneg ((1 : ℂ) - a)) (norm_nonneg ((1 : ℂ) - b))]
  have hp2_pos : 0 < p ^ 2 := by positivity
  have hden_pos : 0 < ‖(1 : ℂ) - a * b / (p : ℂ)‖ := by linarith
  rw [div_le_div_iff₀ (mul_pos hp2_pos hden_pos) hp2_pos]
  nlinarith

lemma norm_prod_sub_one_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (z : ι → ℂ) (C : ι → ℝ)
    (hC : ∀ i ∈ S, 0 ≤ C i) (hz : ∀ i ∈ S, ‖z i - 1‖ ≤ C i) :
    ‖∏ i ∈ S, z i - 1‖ ≤ ∏ i ∈ S, (1 + C i) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hCa : 0 ≤ C a := hC a (Finset.mem_insert_self a s)
    have hza : ‖z a - 1‖ ≤ C a := hz a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hC i (Finset.mem_insert_of_mem hi))
      (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    have hdecomp : z a * (∏ i ∈ s, z i) - 1 =
        (z a - 1) * (∏ i ∈ s, z i - 1) + (z a - 1) + (∏ i ∈ s, z i - 1) := by ring
    rw [hdecomp]
    have htri1 := norm_add_le ((z a - 1) * (∏ i ∈ s, z i - 1) + (z a - 1)) (∏ i ∈ s, z i - 1)
    have htri2 := norm_add_le ((z a - 1) * (∏ i ∈ s, z i - 1)) (z a - 1)
    have hmul_norm : ‖(z a - 1) * (∏ i ∈ s, z i - 1)‖ = ‖z a - 1‖ * ‖∏ i ∈ s, z i - 1‖ :=
      norm_mul _ _
    have hmul : ‖z a - 1‖ * ‖∏ i ∈ s, z i - 1‖ ≤ C a * (∏ i ∈ s, (1 + C i) - 1) :=
      mul_le_mul hza ih' (norm_nonneg _) hCa
    linarith

/-- §6 (`prop:GY-fixedw`), general finite Euler-product tail bound:
if `‖z_i - 1‖ ≤ C_i` with `∑ C_i ≤ 1/4`, then `‖∏ z_i - 1‖ ≤ 2 ∑ C_i`. -/
theorem gy_euler_tail_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (z : ι → ℂ) (C : ι → ℝ)
    (hC : ∀ i ∈ S, 0 ≤ C i) (hz : ∀ i ∈ S, ‖z i - 1‖ ≤ C i)
    (hsum : ∑ i ∈ S, C i ≤ 1 / 4) :
    ‖∏ i ∈ S, z i - 1‖ ≤ 2 * ∑ i ∈ S, C i := by
  have h1 := norm_prod_sub_one_le S z C hC hz
  have hprod : ∏ i ∈ S, (1 + C i) ≤ Real.exp (∑ i ∈ S, C i) := by
    rw [Real.exp_sum]
    exact prod_le_prod_real S (fun i => 1 + C i) (fun i => Real.exp (C i))
      (fun i hi => by linarith [hC i hi])
      (fun i _ => by linarith [Real.add_one_le_exp (C i)])
  set u := ∑ i ∈ S, C i
  have hu0 : 0 ≤ u := Finset.sum_nonneg hC
  have hexp_le : Real.exp u - 1 ≤ 2 * u := by
    have hneg : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u); linarith
    have hmul : (1 - u) * Real.exp u ≤ 1 := by
      calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  linarith

/-- §6 (`prop:GY-fixedw`), prime-tail specialization:
if `‖z_p - 1‖ ≤ 4^(m+1) / p²` on `S`, `∑_{p ∈ S} 1/p² ≤ 1/w`, and `4^(m+1) / w ≤ 1/4`,
then `‖∏_{p ∈ S} z_p - 1‖ ≤ 2^(2m+3) / w`. -/
theorem gy_euler_tail_bound_primes (S : Finset ℕ) (m : ℕ) {w : ℝ}
    (z : ℕ → ℂ)
    (hz : ∀ p ∈ S, ‖z p - 1‖ ≤ (4 : ℝ) ^ (m + 1) / (p : ℝ) ^ 2)
    (hrec : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / w)
    (hw_large : (4 : ℝ) ^ (m + 1) / w ≤ 1 / 4) :
    ‖∏ p ∈ S, z p - 1‖ ≤ (2 : ℝ) ^ (2 * m + 3) / w := by
  let C : ℕ → ℝ := fun p => (4 : ℝ) ^ (m + 1) / (p : ℝ) ^ 2
  have hsum_C : ∑ p ∈ S, C p ≤ (4 : ℝ) ^ (m + 1) / w := by
    have hpull : ∑ p ∈ S, C p = (4 : ℝ) ^ (m + 1) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
      simp only [C, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [hpull]
    calc (4 : ℝ) ^ (m + 1) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ (4 : ℝ) ^ (m + 1) * (1 / w) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = (4 : ℝ) ^ (m + 1) / w := by ring
  have hbound := gy_euler_tail_bound S z C (fun p _ => by positivity) hz (hsum_C.trans hw_large)
  have hpow : 2 * ((4 : ℝ) ^ (m + 1) / w) = (2 : ℝ) ^ (2 * m + 3) / w := by
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
      ring_nf
    rw [h4]
    have h2 : (2 : ℝ) ^ (2 * m + 3) = 2 * (2 : ℝ) ^ (2 * m + 2) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ]
      ring
    rw [h2]; ring
  linarith

/-! ## Section 6: Appendix A.2 (`pvu3-eq:U3unit`) — Unnormalized `U³` indicator norm -/

lemma sum_sq_Ico_int (H : ℕ) :
    6 * ∑ m ∈ Finset.Ico 1 (H + 1), (m : ℤ) ^ 2 =
      (H : ℤ) * ((H : ℤ) + 1) * (2 * (H : ℤ) + 1) := by
  induction H with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    push_cast
    ring

/-- Appendix A.2 (`pvu3-eq:U3unit`), integer identity:
`3 * (H + ∑_{m=1}^{H-1} (H - m)(4m² + 2)) = H⁴ + 2 H²` for all `H ≥ 1`. -/
theorem u3_unit_indicator_norm_int {H : ℕ} (hH : 1 ≤ H) :
    3 * ((H : ℤ) + ∑ m ∈ Finset.Ico 1 H, ((H : ℤ) - (m : ℤ)) * (4 * (m : ℤ) ^ 2 + 2)) =
      (H : ℤ) ^ 4 + 2 * (H : ℤ) ^ 2 := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep :
        ∑ m ∈ Finset.Ico 1 (k + 1), (((k + 1 : ℕ) : ℤ) - (m : ℤ)) * (4 * (m : ℤ) ^ 2 + 2) =
        (∑ m ∈ Finset.Ico 1 k, ((k : ℤ) - (m : ℤ)) * (4 * (m : ℤ) ^ 2 + 2)) +
        ∑ m ∈ Finset.Ico 1 (k + 1), (4 * (m : ℤ) ^ 2 + 2) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
      have htop : (((k + 1 : ℕ) : ℤ) - (k : ℤ)) * (4 * (k : ℤ) ^ 2 + 2) =
          4 * (k : ℤ) ^ 2 + 2 := by push_cast; ring
      rw [htop]
      have hsplit : ∑ m ∈ Finset.Ico 1 k, (((k + 1 : ℕ) : ℤ) - (m : ℤ)) * (4 * (m : ℤ) ^ 2 + 2) =
          (∑ m ∈ Finset.Ico 1 k, ((k : ℤ) - (m : ℤ)) * (4 * (m : ℤ) ^ 2 + 2)) +
          ∑ m ∈ Finset.Ico 1 k, (4 * (m : ℤ) ^ 2 + 2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        push_cast; ring
      rw [hsplit, add_assoc, ← Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
    have htail : 3 * ∑ m ∈ Finset.Ico 1 (k + 1), (4 * (m : ℤ) ^ 2 + 2) =
        2 * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) + 6 * (k : ℤ) := by
      have h1 : ∑ m ∈ Finset.Ico 1 (k + 1), (4 * (m : ℤ) ^ 2 + 2) =
          4 * (∑ m ∈ Finset.Ico 1 (k + 1), (m : ℤ) ^ 2) + 2 * (k : ℤ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico]
        simp only [show k + 1 - 1 = k by omega]
        ring
      rw [h1]
      have hsq := sum_sq_Ico_int k
      linarith
    rw [hstep]
    push_cast at ih ⊢
    linarith

/-- Appendix A.2 (`pvu3-eq:U3unit`), real identity & bounds:
`H + ∑_{m=1}^{H-1} (H - m)(4m² + 2) = H⁴/3 + 2H²/3 ∈ [H⁴/3, H⁴]` for all `H ≥ 1`. -/
theorem u3_unit_indicator_norm {H : ℕ} (hH : 1 ≤ H) :
    let val : ℝ := (H : ℝ) + ∑ m ∈ Finset.Ico 1 H, ((H : ℝ) - (m : ℝ)) * (4 * (m : ℝ) ^ 2 + 2)
    val = (H : ℝ) ^ 4 / 3 + 2 * (H : ℝ) ^ 2 / 3 ∧
      (H : ℝ) ^ 4 / 3 ≤ val ∧ val ≤ (H : ℝ) ^ 4 := by
  intro val
  have hint : (3 : ℝ) * val = (H : ℝ) ^ 4 + 2 * (H : ℝ) ^ 2 := by
    have h := congrArg (Int.cast (R := ℝ)) (u3_unit_indicator_norm_int hH)
    push_cast at h
    exact h
  have heq : val = (H : ℝ) ^ 4 / 3 + 2 * (H : ℝ) ^ 2 / 3 := by linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH2 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (H : ℝ)]
  refine ⟨heq, by nlinarith, by nlinarith⟩

/-! ## Axiom audit -/

#print axioms doubling_lemma_lemP
#print axioms doubling_lemma_lemP_rat
#print axioms cos_pi_div_eight_bound
#print axioms involution_orbit_cos_bound
#print axioms chernoff_lower_tail_half
#print axioms toggle_gen_dist_lower
#print axioms toggle_slot_contraction
#print axioms pigeonhole_reduced_residue_class
#print axioms fixed_error_relsz_from_asymp
#print axioms gy_euler_factor_identity
#print axioms gy_euler_factor_bound
#print axioms gy_euler_tail_bound
#print axioms gy_euler_tail_bound_primes
#print axioms u3_unit_indicator_norm_int
#print axioms u3_unit_indicator_norm

end DigitSums.D6Section36
