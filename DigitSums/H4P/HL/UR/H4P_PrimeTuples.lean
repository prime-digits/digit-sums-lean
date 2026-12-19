import DigitSums.H4P.HL.E.T12_TuplesOfCorr
import DigitSums.H4P.HL.UR.H4P_UrAssembly

/-!
# H4P_PrimeTuples — Paper 4 Corollary `cor:prime-tuples` (`H4P.SpecHL.prime_tuples`)

Paper: `H4-final-v7.5.tex`, Section 4 (`cor:prime-tuples`, lines 113–120 and 461–475).

This module formalizes the complete proof of `H4P.SpecHL.prime_tuples` from:
1. `H4P.SpecHL.ur_uniform` (assembled in `H4P_UrAssembly.lean` from `CoreDualCorrInput`), and
2. `KKL26_PolyPET`: ONE isolated, named literature input structure encapsulating
   **Kravitz–Kuca–Leng [KKL26, Theorem 1.1]** (Adv. Math. 489 (2026), 110796), controlling
   polynomial counting averages of `1`-bounded functions on `[1, N] × [1, H]` by the Gowers
   `U^r(ℤ/Mℤ)` norm of any single slot `i₀`.

Everything between `ur_uniform` + `KKL26_PolyPET` and `H4P.SpecHL.prime_tuples` is proved
**unconditionally** in Lean 4 with zero `sorry`:
- `gowersPow_real_smul`: exact scaling `gowersPow r M (c • F) = c^(2^r) * gowersPow r M F`;
- `eval_poly_bound`: uniform polynomial range bound `|Q_i(h)| ≤ K_Q * N` for `h ≤ κ₂ N^{1/d}`;
- `card_small_shift_le`: injective counting bound for `1 ≤ x + Q_{i₀}(h) < K`;
- `dyadic_decomp_sum`: exact decomposition of `[1, B]` into `[1, K)` plus `≤ log₂ B + 1`
  dyadic blocks `[2^k, min (2^{k+1}) (B + 1)) ⊆ [2^k, 2 · 2^k)`;
- `corrBoundU_of_urUniform_and_KKL26`: full dyadic + rescaling + log-absorption derivation of
  `H4P.HL.E.T12.CorrBoundU`;
- `prime_tuples_of_urUniform_and_KKL26`: exact frozen `type_of% @H4P.SpecHL.prime_tuples`;
- `prime_tuples_of_coreDualCorr_and_KKL26`: direct end-to-end corollary from `CoreDualCorrInput`
  and `KKL26_PolyPET`.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR

open H4P.SpecHL DigitSums.H4P.HL.C H4P.HL.E.T12

/-! ### Unconditional scaling of `gowersPow` by a real scalar -/

lemma conjPow_ofReal_mul (k : ℕ) (c : ℝ) (z : ℂ) :
    conjPow k ((c : ℂ) * z) = (c : ℂ) * conjPow k z := by
  unfold conjPow
  split_ifs
  · rfl
  · rw [map_mul, Complex.conj_ofReal]

/-- Exact homogeneity of `gowersPow` under real scalar multiplication:
`gowersPow r M (fun u => (c : ℂ) * F u) = c ^ (2 ^ r) * gowersPow r M F`. -/
theorem gowersPow_real_smul (r M : ℕ) [NeZero M] (c : ℝ) (F : ZMod M → ℂ) :
    gowersPow r M (fun u => (c : ℂ) * F u) = c ^ (2 ^ r) * gowersPow r M F := by
  unfold gowersPow
  have hprod : ∀ x : ZMod M, ∀ h : Fin r → ZMod M,
      (∏ ω : Fin r → Bool, conjPow (cubeWeight ω) ((c : ℂ) * F (x + dotZ ω h))) =
        ((c ^ (2 ^ r) : ℝ) : ℂ) *
          ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h)) := by
    intro x h
    simp_rw [conjPow_ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  simp_rw [hprod, ← Finset.mul_sum]
  have hre : (((M : ℂ) ^ (r + 1))⁻¹ * (((c ^ (2 ^ r) : ℝ) : ℂ) *
      ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
        ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h)))).re =
      c ^ (2 ^ r) *
        (((M : ℂ) ^ (r + 1))⁻¹ *
          ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
            ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))).re := by
    have hcomm : ((M : ℂ) ^ (r + 1))⁻¹ * (((c ^ (2 ^ r) : ℝ) : ℂ) *
        ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
          ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))) =
        ((c ^ (2 ^ r) : ℝ) : ℂ) * (((M : ℂ) ^ (r + 1))⁻¹ *
          ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
            ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))) := by ring
    rw [hcomm, Complex.re_ofReal_mul]
  exact hre

/-! ### Unconditional polynomial range bound and small-argument count -/

/-- For `Q ∈ ℤ[X]` with `deg Q ≤ d` and `1 ≤ h ≤ H ≤ κ₂ * N^(1/d)`,
`|(Q.eval h : ℝ)| ≤ (∑ j ≤ d, |Q.coeff j|) * κ₂^d * N`. -/
theorem eval_poly_le (d : ℕ) (hd : 1 ≤ d) (Q : ℤ[X]) (hdeg : Q.natDegree ≤ d)
    (κ₂ : ℝ) (_hκ₂ : 0 < κ₂) (N H : ℕ) (hN : 1 ≤ N)
    (hH : (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ))) (h : ℕ) (hh1 : 1 ≤ h) (hhH : h ≤ H) :
    |((Q.eval (h : ℤ) : ℤ) : ℝ)| ≤
      (∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)|) * κ₂ ^ d * (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hh_le_H : (h : ℝ) ≤ H := by exact_mod_cast hhH
  have hHd : (H : ℝ) ^ d ≤ κ₂ ^ d * (N : ℝ) := by
    have h1 : (H : ℝ) ^ d ≤ (κ₂ * (N : ℝ) ^ (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg H) hH d
    have h2 : (κ₂ * (N : ℝ) ^ (1 / (d : ℝ))) ^ d = κ₂ ^ d * ((N : ℝ) ^ (1 / (d : ℝ))) ^ d :=
      mul_pow _ _ _
    have h3 : ((N : ℝ) ^ (1 / (d : ℝ))) ^ d = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [one_div_mul_cancel hd0, Real.rpow_one]
    rw [h2, h3] at h1
    exact h1
  have hhd : (h : ℝ) ^ d ≤ κ₂ ^ d * (N : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le_H d).trans hHd
  have heval : ((Q.eval (h : ℤ) : ℤ) : ℝ) = ∑ j ∈ range (d + 1), (Q.coeff j : ℝ) * (h : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    push_cast
    rfl
  rw [heval]
  calc |∑ j ∈ range (d + 1), (Q.coeff j : ℝ) * (h : ℝ) ^ j|
      ≤ ∑ j ∈ range (d + 1), |(Q.coeff j : ℝ) * (h : ℝ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)| * (h : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (h : ℝ) ^ j from pow_nonneg (Nat.cast_nonneg h) j)]
    _ ≤ ∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)| * (h : ℝ) ^ d := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh_ge1 hjd) (abs_nonneg _)
    _ = (∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)|) * (h : ℝ) ^ d := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)|) * (κ₂ ^ d * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hhd (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ j ∈ range (d + 1), |(Q.coeff j : ℝ)|) * κ₂ ^ d * (N : ℝ) := by ring

/-- For fixed `h` and `K : ℕ`, at most `K` integers `x ∈ Icc 1 N` satisfy `1 ≤ x + q < K`. -/
theorem card_x_shift_lt_le (N K : ℕ) (q : ℤ) :
    ((Icc 1 N).filter (fun x : ℕ => 1 ≤ (x : ℤ) + q ∧ (x : ℤ) + q < (K : ℤ))).card ≤ K := by
  let f : ℕ → ℕ := fun x => ((x : ℤ) + q).toNat
  have hinj : Set.InjOn f ↑((Icc 1 N).filter (fun x : ℕ => 1 ≤ (x : ℤ) + q ∧ (x : ℤ) + q < (K : ℤ))) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    simp only [mem_coe, mem_filter] at hx₁ hx₂
    dsimp only [f] at hEq
    have h1 : (((x₁ : ℤ) + q).toNat : ℤ) = (x₁ : ℤ) + q := Int.toNat_of_nonneg (by omega)
    have h2 : (((x₂ : ℤ) + q).toNat : ℤ) = (x₂ : ℤ) + q := Int.toNat_of_nonneg (by omega)
    have h3 : (x₁ : ℤ) + q = (x₂ : ℤ) + q := by rw [← h1, ← h2, hEq]
    omega
  have hsub : ((Icc 1 N).filter (fun x : ℕ => 1 ≤ (x : ℤ) + q ∧ (x : ℤ) + q < (K : ℤ))).image f ⊆
      range K := by
    intro y hy
    rcases mem_image.1 hy with ⟨x, hx, rfl⟩
    simp only [mem_filter] at hx
    simp only [mem_range, f]
    omega
  calc ((Icc 1 N).filter (fun x : ℕ => 1 ≤ (x : ℤ) + q ∧ (x : ℤ) + q < (K : ℤ))).card
      = (((Icc 1 N).filter (fun x : ℕ => 1 ≤ (x : ℤ) + q ∧ (x : ℤ) + q < (K : ℤ))).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (range K).card := Finset.card_le_card hsub
    _ = K := Finset.card_range K

/-- Exact dyadic partition of `[K, B]` (`1 ≤ K`, `B ≥ 1`): every integer `n ∈ [K, B]` belongs
to a unique dyadic block `[max K (2^k), min (2^(k+1)) (B + 1))` for `k ∈ range (Nat.log 2 B + 1)`. -/
theorem indicator_Icc_eq_sum_dyadic (K B : ℕ) (hK : 1 ≤ K) (_hB : 1 ≤ B) (n : ℕ) :
    (if K ≤ n ∧ n ≤ B then (1 : ℂ) else 0) =
      ∑ k ∈ range (Nat.log 2 B + 1),
        if n ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) then (1 : ℂ) else 0 := by
  by_cases hn : K ≤ n ∧ n ≤ B
  · simp only [hn, and_self, ↓reduceIte]
    have hn_pos : 1 ≤ n := le_trans hK hn.1
    let k₀ : ℕ := Nat.log 2 n
    have hk₀_mem : k₀ ∈ range (Nat.log 2 B + 1) := by
      rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hn.2)
    rw [Finset.sum_eq_single k₀]
    · have h1 : 2 ^ k₀ ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : n < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hmem : n ∈ Ico (max K (2 ^ k₀)) (min (2 ^ (k₀ + 1)) (B + 1)) := by
        rw [mem_Ico]
        exact ⟨max_le hn.1 h1, lt_min h2 (by omega)⟩
      simp [hmem]
    · intro k _ hkne
      have hnot : n ∉ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) := by
        intro hmem
        rw [mem_Ico] at hmem
        have hlo : 2 ^ k ≤ n := le_trans (le_max_right _ _) hmem.1
        have hhi : n < 2 ^ (k + 1) := lt_of_lt_of_le hmem.2 (min_le_left _ _)
        have hkeq : k = Nat.log 2 n := by
          have hle1 : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hlo
          have hlt2 : Nat.log 2 n < k + 1 :=
            Nat.log_lt_of_lt_pow (by omega) hhi
          omega
        exact hkne hkeq
      simp [hnot]
    · intro hnot; exact absurd hk₀_mem hnot
  · simp only [hn, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : n ∉ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) := by
      intro hmem
      rw [mem_Ico] at hmem
      have h1 : K ≤ n := le_trans (le_max_left _ _) hmem.1
      have h2 : n ≤ B := Nat.lt_succ_iff.1 (lt_of_lt_of_le hmem.2 (min_le_right _ _))
      exact hn ⟨h1, h2⟩
    simp [hnot]

/-! ### Isolated literature input: Kravitz–Kuca–Leng [KKL26, Theorem 1.1] -/

/-- **Isolated literature input (`KKL26_PolyPET`)**:
Kravitz–Kuca–Leng, *Quantitative concatenation for polynomial configurations*,
Adv. Math. 489 (2026), 110796, Theorem 1.1 (cited in Paper 4 `H4-final-v7.5.tex`, Proof of
`cor:prime-tuples`, lines 461–475).

For polynomials `Q₁, …, Q_ℓ ∈ ℤ[h]` of degree `≤ d` with pairwise distinct `h^d`-coefficients,
aspect-ratio bounds `0 < κ₁ ≤ κ₂`, and a fixed range multiplier `K_B ≥ 1`:
there exist a Gowers order `r ≥ 2`, exponents `c₁, c₂ > 0`, and a constant `C_PET ≥ 0` such that
for any slot `i₀`, any `N ≥ 1`, any `H` with `κ₁ N^{1/d} ≤ H ≤ κ₂ N^{1/d}`, `B = K_B * N`,
`M = 8 * B`, and any `1`-bounded functions `f_i : ℤ → ℂ` supported on `[1, B]`,
the polynomial average `∑_{x≤N, h≤H} ∏_i f_i(x + Q_i(h))` is controlled by the Gowers
`U^r(ℤ/Mℤ)` norm of the `i₀`-th function `u ↦ f_{i₀}(u.val)`:
`‖∑_{x≤N, h≤H} ∏_i f_i(x + Q_i(h))‖ ≤ C_PET * H * N * ((max (gowersPow r M f̃_{i₀}) 0)^c₁ + N^(-c₂))`. -/
structure KKL26_PolyPET : Prop where
  poly_pet :
    ∀ (d : ℕ), 1 ≤ d → ∀ (ℓ : ℕ) (Q : Fin ℓ → ℤ[X]), (∀ i, (Q i).natDegree ≤ d) →
      (∀ i i', i ≠ i' → (Q i).coeff d ≠ (Q i').coeff d) →
      ∀ (κ₁ κ₂ : ℝ), 0 < κ₁ → κ₁ ≤ κ₂ → ∀ (K_B : ℕ) (hKB : 1 ≤ K_B),
        ∃ (r : ℕ), 2 ≤ r ∧ ∃ (c₁ c₂ C_PET : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ C_PET ∧
          ∀ (i₀ : Fin ℓ) (N H : ℕ) (hN : 1 ≤ N),
            κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
            ∀ (f : Fin ℓ → ℤ → ℂ),
              (∀ i n, ‖f i n‖ ≤ 1) →
              (∀ i n, n ≤ 0 ∨ ((K_B * N : ℕ) : ℤ) < n → f i n = 0) →
              haveI : NeZero (8 * (K_B * N)) :=
                ⟨Nat.mul_ne_zero (by norm_num) (Nat.mul_ne_zero (by omega) (by omega))⟩
              ‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, f i ((x : ℤ) + (Q i).eval (h : ℤ))‖ ≤
                C_PET * (H : ℝ) * (N : ℝ) *
                  ((max (gowersPow r (8 * (K_B * N)) (fun u => f i₀ (u.val : ℤ))) 0) ^ c₁ +
                    (N : ℝ) ^ (-c₂))

/-! ### Unconditional assembly of `CorrBoundU` and `H4P.SpecHL.prime_tuples` -/

/-- Helper: `(Real.log (2 * (K_B * N)) + 1) ^ p ≤ K * N ^ ε` for any `p : ℕ`, `ε > 0`, `N ≥ 1`. -/
lemma log_pow_le_rpow (K_B p : ℕ) (hKB : 1 ≤ K_B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_log : ℝ, 0 ≤ C_log ∧ ∀ N : ℕ, 1 ≤ N →
      (Real.log (2 * ((K_B * N : ℕ) : ℝ)) + 1) ^ p ≤ C_log * (N : ℝ) ^ ε := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_le_one, fun N hN => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hN) hε.le
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.pos_of_ne_zero hp)
    let η : ℝ := ε / (p : ℝ)
    have hη : 0 < η := div_pos hε hp_pos
    let A : ℝ := ((2 * (K_B : ℝ)) ^ η / η + 1)
    have hA0 : 0 ≤ A := by positivity
    refine ⟨A ^ p, pow_nonneg hA0 p, fun N hN => ?_⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hKB0 : (0 : ℝ) < K_B := by exact_mod_cast hKB
    have hlog_le : Real.log (2 * ((K_B * N : ℕ) : ℝ)) ≤
        (2 * (K_B : ℝ)) ^ η / η * (N : ℝ) ^ η := by
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * ((K_B * N : ℕ) : ℝ)) hη
      have h2 : (2 * ((K_B * N : ℕ) : ℝ)) ^ η = (2 * (K_B : ℝ)) ^ η * (N : ℝ) ^ η := by
        push_cast
        rw [show 2 * ((K_B : ℝ) * (N : ℝ)) = (2 * (K_B : ℝ)) * (N : ℝ) by ring,
          Real.mul_rpow (by positivity) hN0.le]
      rw [h2] at h1
      calc Real.log (2 * ((K_B * N : ℕ) : ℝ))
          ≤ (2 * (K_B : ℝ)) ^ η * (N : ℝ) ^ η / η := h1
        _ = (2 * (K_B : ℝ)) ^ η / η * (N : ℝ) ^ η := by ring
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
    have hbase : Real.log (2 * ((K_B * N : ℕ) : ℝ)) + 1 ≤ A * (N : ℝ) ^ η := by
      show Real.log (2 * ((K_B * N : ℕ) : ℝ)) + 1 ≤ ((2 * (K_B : ℝ)) ^ η / η + 1) * (N : ℝ) ^ η
      nlinarith
    have hnn : 0 ≤ Real.log (2 * ((K_B * N : ℕ) : ℝ)) + 1 := by
      have hge1 : (1 : ℝ) ≤ 2 * ((K_B * N : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ K_B := by exact_mod_cast hKB
        push_cast; nlinarith
      linarith [Real.log_nonneg hge1]
    have hpow := pow_le_pow_left₀ hnn hbase p
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ η) p, ← Real.rpow_mul hN0.le] at hpow
    have hηp : η * (p : ℝ) = ε := div_mul_cancel₀ ε hp_pos.ne'
    rwa [hηp] at hpow

/-- **Unconditional single-tuple correlation bound (`corr_single_tau_bound`)**:
given `ur_uniform` and `KKL26_PolyPET`, every nontrivial character tuple `τ ∈ (tuplesT m).erase 0`
satisfies `‖corrT Q P b m N H τ‖ ≤ C_τ * H * N^(1 - δ_τ)` with explicit dyadic decomposition
and rescaling. -/
theorem corr_single_tau_bound
    (hUR : type_of% @H4P.SpecHL.ur_uniform)
    (hKKL : KKL26_PolyPET)
    {ℓ : ℕ} (d : ℕ) (hd : 1 ≤ d) (Q : Fin ℓ → ℤ[X])
    (hQdeg : ∀ i, (Q i).natDegree ≤ d)
    (hQ : ∀ i i', i ≠ i' → (Q i).coeff d ≠ (Q i').coeff d)
    (P : Fin ℓ → ℤ[X]) (hP : ∀ i, 1 ≤ (P i).natDegree ∧ 0 < (P i).leadingCoeff)
    (b m : Fin ℓ → ℕ) (hb : ∀ i, 2 ≤ b i) (_hm : ∀ i, 1 ≤ m i)
    (hcop : ∀ i, Nat.Coprime (m i) (b i - 1))
    (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (τ : Fin ℓ → ℕ) (hτ : τ ∈ (tuplesT m).erase (fun _ => 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ H : ℕ,
      κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
        ‖corrT Q P b m N H τ‖ ≤ C * H * (N : ℝ) ^ (1 - δ) := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  -- Step 1: Pick the nonresonant slot `i₀` via `C_U6.tuple_nonresonant`
  obtain ⟨i₀, hτ1, hτm, hγ⟩ := tuple_nonresonant b m hb hcop τ hτ
  let γ : ℝ := (τ i₀ : ℝ) / (m i₀ : ℝ)
  -- Step 2: Uniform range multiplier `K_B ≥ 1` so `x + Q_i(h) ≤ K_B * N` for all `x ≤ N, h ≤ H, i`
  let Qsum : ℝ := ∑ i : Fin ℓ, ∑ j ∈ range (d + 1), |((Q i).coeff j : ℝ)|
  let K_B : ℕ := Nat.ceil (1 + Qsum * κ₂ ^ d) + 1
  have hKB1 : 1 ≤ K_B := by omega
  have hrange : ∀ N H : ℕ, 1 ≤ N → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
      ∀ x ∈ Icc 1 N, ∀ h ∈ Icc 1 H, ∀ i : Fin ℓ,
        (x : ℤ) + (Q i).eval (h : ℤ) ≤ ((K_B * N : ℕ) : ℤ) := by
    intro N H hN hH x hx h hh i
    have hxN : (x : ℝ) ≤ N := by exact_mod_cast (mem_Icc.1 hx).2
    have hhh := mem_Icc.1 hh
    have hev := eval_poly_le d hd (Q i) (hQdeg i) κ₂ hκ₂ N H hN hH h hhh.1 hhh.2
    have hQi_le : (∑ j ∈ range (d + 1), |((Q i).coeff j : ℝ)|) ≤ Qsum :=
      Finset.single_le_sum (f := fun i' => ∑ j ∈ range (d + 1), |((Q i').coeff j : ℝ)|)
        (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hκd0 : (0 : ℝ) ≤ κ₂ ^ d := pow_nonneg hκ₂.le d
    have hreal : ((x : ℤ) + (Q i).eval (h : ℤ) : ℝ) ≤ ((K_B * N : ℕ) : ℝ) := by
      have hceil : 1 + Qsum * κ₂ ^ d ≤ (K_B : ℝ) := by
        have h1 : 1 + Qsum * κ₂ ^ d ≤ (Nat.ceil (1 + Qsum * κ₂ ^ d) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (1 + Qsum * κ₂ ^ d) : ℝ) ≤ (K_B : ℝ) := by
          exact_mod_cast (show Nat.ceil (1 + Qsum * κ₂ ^ d) ≤ K_B by omega)
        linarith
      have h3 : (((Q i).eval (h : ℤ) : ℤ) : ℝ) ≤ Qsum * κ₂ ^ d * (N : ℝ) :=
        (le_abs_self _).trans (hev.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQi_le hκd0) hN0))
      push_cast
      nlinarith
    exact_mod_cast hreal
  -- Step 3: Obtain Gowers order `r ≥ 2` and PET exponents `c₁, c₂, C_PET` from `KKL26_PolyPET`
  obtain ⟨r, hr, c₁, c₂, C_PET, hc₁, hc₂, hCPET, hPET⟩ :=
    hKKL.poly_pet d hd ℓ Q hQdeg hQ κ₁ κ₂ hκ₁ hκ K_B hKB1
  -- Step 4: Obtain `U^r` uniformity exponent `c_U > 0` and constant `C_U` from `ur_uniform`
  obtain ⟨c_U, hcU, _, _, hUR_all⟩ :=
    hUR (b i₀) (hb i₀) (P i₀).natDegree (hP i₀).1 γ hγ 0 r hr
  obtain ⟨C_U, hUR_i0⟩ := hUR_all (P i₀) rfl (hP i₀).2
    (fun n => ArithmeticFunction.vonMangoldt n) (Or.inr (Or.inl rfl))
  -- Choose final power saving `δ = (1/2) * min (min (c_U * c₁ / 2) c₂) (1 / 2)`
  let δ₀ : ℝ := min (min (c_U * c₁ / 2) c₂) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by positivity) hc₂) (by norm_num)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := by positivity
  -- Absorb `(log(2 K_B N) + 1)^(ℓ + 1)` into `C_log * N^δ`
  obtain ⟨C_log, hClog0, hlog_abs⟩ := log_pow_le_rpow K_B (ℓ + 1) hKB1 δ hδ_pos
  let C_U' : ℝ := (max C_U 0 * (4 : ℝ) ^ c_U) ^ c₁ + 1
  have hCU'0 : 0 ≤ C_U' := by positivity
  let C_tot : ℝ := C_log * (1 + 2 * C_PET * C_U')
  refine ⟨δ, hδ_pos, C_tot, ?_⟩
  intro N hN H hH1 hH2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let B : ℕ := K_B * N
  have hB1 : 1 ≤ B := by
    have : 1 * 1 ≤ K_B * N := Nat.mul_le_mul hKB1 hN
    simpa [B] using this
  let L : ℝ := Real.log (2 * (B : ℝ)) + 1
  have hL_ge1 : 1 ≤ L := by
    have h2B : (1 : ℝ) ≤ 2 * (B : ℝ) := by
      have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      linarith
    linarith [Real.log_nonneg h2B]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  -- Cutoff `K = max (Nat.sqrt N) 1`
  let K : ℕ := max (Nat.sqrt N) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_le : (K : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    simp only [K, Nat.cast_max, Nat.cast_one]
    exact max_le h1 h2
  -- Define the base `1`-bounded factor `g i n` supported on `[1, B]`
  let g : Fin ℓ → ℤ → ℂ := fun i n =>
    if 1 ≤ n ∧ n ≤ (B : ℤ) then
      ((vMZ n / L : ℝ) : ℂ) * e ((τ i : ℝ) * (sb (b i) ((P i).eval n) : ℝ) / (m i : ℝ))
    else 0
  have hg_le1 : ∀ i n, ‖g i n‖ ≤ 1 := by
    intro i n
    dsimp only [g]
    split_ifs with hn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      have hv0 : 0 ≤ vMZ n := ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_div, abs_of_nonneg hv0, abs_of_pos hL_pos, div_le_one hL_pos]
      have hnt_pos : 0 < n.toNat := by omega
      have hnt_le : (n.toNat : ℝ) ≤ 2 * (B : ℝ) := by
        have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        have hleB : (n.toNat : ℤ) ≤ (B : ℤ) := by omega
        have hleB' : (n.toNat : ℝ) ≤ (B : ℝ) := by exact_mod_cast hleB
        linarith
      calc vMZ n = ArithmeticFunction.vonMangoldt n.toNat := rfl
        _ ≤ Real.log (n.toNat : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (2 * (B : ℝ)) := Real.log_le_log (by exact_mod_cast hnt_pos) hnt_le
        _ ≤ L := by linarith
    · simp
  have hg_supp : ∀ i n, n ≤ 0 ∨ (B : ℤ) < n → g i n = 0 := by
    intro i n hn
    dsimp only [g]
    have hnot : ¬ (1 ≤ n ∧ n ≤ (B : ℤ)) := by omega
    simp [hnot]
  -- Rescaling identity: `corrT = L^ℓ * ∑_{x, h} ∏_i g i (x + Q_i(h))`
  have hcorr_eq : corrT Q P b m N H τ =
      ((L ^ ℓ : ℝ) : ℂ) * ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H,
        ∏ i, g i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
    unfold corrT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hLprod : ((L ^ ℓ : ℝ) : ℂ) = ∏ _i : Fin ℓ, (L : ℂ) := by
      simp [Finset.prod_const]
    rw [hLprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hleB : (x : ℤ) + (Q i).eval (h : ℤ) ≤ (B : ℤ) := hrange N H hN hH2 x hx h hh i
    dsimp only [g]
    by_cases hpos : 1 ≤ (x : ℤ) + (Q i).eval (h : ℤ)
    · simp only [hpos, hleB, and_self, ↓reduceIte]
      have hcancel : (L : ℂ) * ((vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) / L : ℝ) : ℂ) =
          (vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hL_pos.ne']
      rw [← mul_assoc, hcancel]
    · have hv0 : vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) = 0 := by
        unfold vMZ vM
        have hto0 : ((x : ℤ) + (Q i).eval (h : ℤ)).toNat = 0 := by omega
        rw [hto0]; exact ArithmeticFunction.map_zero
      simp [hpos, hv0]
  -- Split `g i₀` into small `[1, K)` and dyadic `[K, B]`
  let gSmall : Fin ℓ → ℤ → ℂ := fun i n =>
    if i = i₀ then (if 1 ≤ n ∧ n < (K : ℤ) then g i₀ n else 0) else g i n
  let gDyad : ℕ → Fin ℓ → ℤ → ℂ := fun k i n =>
    if i = i₀ then
      (if 1 ≤ n ∧ n.toNat ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) then g i₀ n else 0)
    else g i n
  have hsplit_pt : ∀ x ∈ Icc 1 N, ∀ h ∈ Icc 1 H,
      (∏ i, g i ((x : ℤ) + (Q i).eval (h : ℤ))) =
        (∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) +
        ∑ k ∈ range (Nat.log 2 B + 1), ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
    intro x hx h hh
    let n₀ : ℤ := (x : ℤ) + (Q i₀).eval (h : ℤ)
    have hgi0_split : g i₀ n₀ = gSmall i₀ n₀ + ∑ k ∈ range (Nat.log 2 B + 1), gDyad k i₀ n₀ := by
      dsimp only [gSmall, gDyad]
      simp only [↓reduceIte]
      by_cases hpos : 1 ≤ n₀
      · have hleB : n₀ ≤ (B : ℤ) := hrange N H hN hH2 x hx h hh i₀
        by_cases hltK : n₀ < (K : ℤ)
        · simp only [hpos, true_and, hltK, ↓reduceIte]
          have hsum0 : ∑ k ∈ range (Nat.log 2 B + 1),
              (if n₀.toNat ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1))
                then g i₀ n₀ else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : n₀.toNat ∉ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) := by
              intro hmem
              rw [mem_Ico] at hmem
              have : K ≤ n₀.toNat := le_trans (le_max_left _ _) hmem.1
              have hto : (n₀.toNat : ℤ) = n₀ := Int.toNat_of_nonneg (by omega)
              omega
            simp only [hnot, ↓reduceIte]
          rw [hsum0, add_zero]
        · simp only [hpos, true_and, hltK, ↓reduceIte, zero_add]
          have hto : (n₀.toNat : ℤ) = n₀ := Int.toNat_of_nonneg (by omega)
          have hKB_n : K ≤ n₀.toNat ∧ n₀.toNat ≤ B := by omega
          have hind := indicator_Icc_eq_sum_dyadic K B hK1 hB1 n₀.toNat
          simp only [hKB_n, and_self, ↓reduceIte] at hind
          calc g i₀ n₀ = 1 * g i₀ n₀ := (one_mul _).symm
            _ = (∑ k ∈ range (Nat.log 2 B + 1),
                  if n₀.toNat ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1))
                    then (1 : ℂ) else 0) * g i₀ n₀ := by rw [← hind]
            _ = ∑ k ∈ range (Nat.log 2 B + 1),
                  (if n₀.toNat ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1))
                    then (1 : ℂ) else 0) * g i₀ n₀ := Finset.sum_mul _ _ _
            _ = ∑ k ∈ range (Nat.log 2 B + 1),
                  if n₀.toNat ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1))
                    then g i₀ n₀ else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                split_ifs <;> simp
      · have hg0 : g i₀ n₀ = 0 := hg_supp i₀ n₀ (Or.inl (by omega))
        simp [hg0, hpos]
    have hprod_factor : ∀ (F : Fin ℓ → ℂ),
        (∏ i, F i) = F i₀ * ∏ i ∈ Finset.univ.erase i₀, F i := fun F =>
      (Finset.mul_prod_erase Finset.univ F (mem_univ i₀)).symm
    have hother_small : (∏ i ∈ Finset.univ.erase i₀, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) =
        ∏ i ∈ Finset.univ.erase i₀, g i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (mem_erase.1 hi).1
      simp [gSmall, hne]
    have hother_dyad : ∀ k, (∏ i ∈ Finset.univ.erase i₀, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))) =
        ∏ i ∈ Finset.univ.erase i₀, g i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
      intro k
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (mem_erase.1 hi).1
      simp [gDyad, hne]
    rw [hprod_factor (fun i => g i ((x : ℤ) + (Q i).eval (h : ℤ))),
      hprod_factor (fun i => gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))), hother_small]
    simp_rw [hprod_factor (fun i => gDyad _ i ((x : ℤ) + (Q i).eval (h : ℤ))), hother_dyad,
      ← Finset.sum_mul, ← add_mul]
    rw [← hgi0_split]
  -- Bound the small part: `‖∑_{x, h} ∏_i gSmall i (x + Q_i(h))‖ ≤ H * N^(1/2)`
  have hSmall_bound : ‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H,
      ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖ ≤ (H : ℝ) * (N : ℝ) ^ (1 - δ₀) := by
    have hswap : (∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) =
        ∑ h ∈ Icc 1 H, ∑ x ∈ Icc 1 N, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ)) :=
      Finset.sum_comm
    rw [hswap]
    have hinner : ∀ h ∈ Icc 1 H,
        ‖∑ x ∈ Icc 1 N, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖ ≤ (K : ℝ) := by
      intro h _
      have hfilt : (∑ x ∈ Icc 1 N, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) =
          ∑ x ∈ (Icc 1 N).filter (fun x : ℕ =>
              1 ≤ (x : ℤ) + (Q i₀).eval (h : ℤ) ∧ (x : ℤ) + (Q i₀).eval (h : ℤ) < (K : ℤ)),
            ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rfl
        · refine Finset.prod_eq_zero (mem_univ i₀) ?_
          dsimp only [gSmall]
          simp [hx]
      rw [hfilt]
      calc ‖∑ x ∈ (Icc 1 N).filter (fun x : ℕ =>
              1 ≤ (x : ℤ) + (Q i₀).eval (h : ℤ) ∧ (x : ℤ) + (Q i₀).eval (h : ℤ) < (K : ℤ)),
            ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖
          ≤ ∑ x ∈ (Icc 1 N).filter (fun x : ℕ =>
              1 ≤ (x : ℤ) + (Q i₀).eval (h : ℤ) ∧ (x : ℤ) + (Q i₀).eval (h : ℤ) < (K : ℤ)),
            ‖∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ (Icc 1 N).filter (fun x : ℕ =>
              1 ≤ (x : ℤ) + (Q i₀).eval (h : ℤ) ∧ (x : ℤ) + (Q i₀).eval (h : ℤ) < (K : ℤ)),
            (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => prod_norm_le_one _ _ fun i _ => ?_
            dsimp only [gSmall]
            split_ifs
            · exact hg_le1 i₀ _
            · simp
            · exact hg_le1 i _
        _ = (((Icc 1 N).filter (fun x : ℕ =>
              1 ≤ (x : ℤ) + (Q i₀).eval (h : ℤ) ∧ (x : ℤ) + (Q i₀).eval (h : ℤ) < (K : ℤ))).card : ℝ) := by simp
        _ ≤ (K : ℝ) := by exact_mod_cast card_x_shift_lt_le N K ((Q i₀).eval (h : ℤ))
    have hpow : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right (min (c_U * c₁ / 2) c₂) (1 / 2 : ℝ)])
    calc ‖∑ h ∈ Icc 1 H, ∑ x ∈ Icc 1 N, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖
        ≤ ∑ h ∈ Icc 1 H, ‖∑ x ∈ Icc 1 N, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Icc 1 H, (K : ℝ) := Finset.sum_le_sum hinner
      _ = (H : ℝ) * (K : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (H : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg H)
      _ ≤ (H : ℝ) * (N : ℝ) ^ (1 - δ₀) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H)
  -- Bound each dyadic block `k ∈ range (Nat.log 2 B + 1)` via `KKL26_PolyPET` + `ur_uniform`
  have hDyad_bound : ∀ k ∈ range (Nat.log 2 B + 1),
      ‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖ ≤
        C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀) := by
    intro k hk
    have hk_le : k ≤ Nat.log 2 B := Nat.lt_succ_iff.1 (mem_range.1 hk)
    let a_k : ℕ := max K (2 ^ k)
    let a'_k : ℕ := min (2 ^ (k + 1)) (B + 1)
    by_cases hemp : a'_k ≤ a_k
    · -- Empty dyadic block
      have hzero : (∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H,
          ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun h _ => ?_
        refine Finset.prod_eq_zero (mem_univ i₀) ?_
        have hIco : Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1)) = ∅ :=
          Finset.Ico_eq_empty_of_le hemp
        dsimp only [gDyad]
        simp only [↓reduceIte, hIco, notMem_empty, and_false]
      rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCPET hCU'0) (Nat.cast_nonneg H))
        (Real.rpow_nonneg hN0.le _)
    · -- Nonempty dyadic block: `a_k < a'_k`, hence `K < 2^(k+1)` and `N^(1/2) / 4 ≤ 2^k`
      have : NeZero (8 * (K_B * N)) :=
        ⟨Nat.mul_ne_zero (by norm_num) (Nat.mul_ne_zero (by omega) (by omega))⟩
      have hPET_k := hPET i₀ N H hN hH1 hH2 (gDyad k)
        (fun i n => by
          dsimp only [gDyad]
          split_ifs
          · exact hg_le1 i₀ n
          · simp
          · exact hg_le1 i n)
        (fun i n hn => by
          dsimp only [gDyad]
          split_ifs
          · exact hg_supp i₀ n hn
          · rfl
          · exact hg_supp i n hn)
      -- Identify `fun u => gDyad k i₀ (u.val : ℤ)` with `L⁻¹ • Fur Λ (b i₀) (P i₀) γ 0 a_k a'_k u.val`
      have h2k_le_B : 2 ^ k ≤ B :=
        (Nat.pow_le_pow_right (by norm_num) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
      have hM_ge : 4 * (2 ^ k) ≤ 8 * (K_B * N) := by
        change 4 * (2 ^ k) ≤ 8 * B; omega
      have hfn_eq : (fun u : ZMod (8 * (K_B * N)) => gDyad k i₀ (u.val : ℤ)) =
          fun u : ZMod (8 * (K_B * N)) =>
            ((L⁻¹ : ℝ) : ℂ) * Fur (fun n => ArithmeticFunction.vonMangoldt n)
              (b i₀) (P i₀) γ 0 a_k a'_k u.val := by
        funext u
        dsimp only [gDyad, g, Fur]
        simp only [↓reduceIte, Polynomial.eval_zero, add_zero]
        by_cases hmem : u.val ∈ Ico (max K (2 ^ k)) (min (2 ^ (k + 1)) (B + 1))
        · have hu1 : 1 ≤ (u.val : ℤ) := by
            have := (mem_Ico.1 hmem).1
            have : K ≤ u.val := le_trans (le_max_left _ _) this
            omega
          have huB : (u.val : ℤ) ≤ (B : ℤ) := by
            have := (mem_Ico.1 hmem).2
            have : u.val < B + 1 := lt_of_lt_of_le this (min_le_right _ _)
            omega
          have htoNat : ((u.val : ℤ)).toNat = u.val := Int.toNat_natCast u.val
          have hmem' : u.val ∈ Ico a_k a'_k := hmem
          simp only [hmem, hmem', hu1, huB, htoNat, and_self, ↓reduceIte]
          have harg : (τ i₀ : ℝ) * (sb (b i₀) ((P i₀).eval (u.val : ℤ)) : ℝ) / (m i₀ : ℝ) =
              γ * (sb (b i₀) ((P i₀).eval (u.val : ℤ)) : ℝ) := by dsimp only [γ]; ring
          rw [harg]
          unfold vMZ vM
          rw [htoNat, div_eq_inv_mul, Complex.ofReal_mul, mul_assoc]
        · have hmem' : u.val ∉ Ico a_k a'_k := hmem
          simp only [hmem, hmem', Int.toNat_natCast, and_false, ↓reduceIte, mul_zero]
      -- Apply `gowersPow_real_smul` and `ur_uniform` at scale `2^k`
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have ha_k_ge : 2 ^ k ≤ a_k := le_max_right _ _
      have ha'_k_le : a'_k ≤ 2 * 2 ^ k := by
        have h1 : a'_k ≤ 2 ^ (k + 1) := min_le_left _ _
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      have hUR_k := (hUR_i0 (2 ^ k) h2k_pos a_k a'_k ha_k_ge ha'_k_le 0
        (by simp) (8 * (K_B * N)) hM_ge).1
      -- Bound `gowersPow r M (gDyad k i₀) ≤ max C_U 0 * 4^c_U * N^(-c_U / 2)`
      have hratio_le1 : ((2 ^ k : ℕ) : ℝ) / ((8 * (K_B * N) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < 8 * (K_B * N) by omega))]
        exact_mod_cast (show 2 ^ k ≤ 8 * (K_B * N) by omega)
      have hratio_pow : (((2 ^ k : ℕ) : ℝ) / ((8 * (K_B * N) : ℕ) : ℝ)) ^ (r + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) hratio_le1
      have h2k_lb : (N : ℝ) ^ (1 / 2 : ℝ) / 4 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have hKlt : K < 2 ^ (k + 1) := by
          have : a_k < a'_k := by omega
          have h1 : K ≤ a_k := le_max_left _ _
          have h2 : a'_k ≤ 2 ^ (k + 1) := min_le_left _ _
          omega
        have hsqrt_le_K : (Nat.sqrt N : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left _ _
        have hN_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) < (Nat.sqrt N : ℝ) + 1 := by
          rw [← Real.sqrt_eq_rpow]
          have hlt : N < (Nat.sqrt N + 1) ^ 2 := by
            rw [sq]; exact Nat.lt_succ_sqrt N
          have hltR : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
          exact (Real.sqrt_lt' (by positivity)).2 hltR
        have hK_ge_half : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K : ℝ) := by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          linarith
        have h2k1 : (K : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
          have : K ≤ 2 * 2 ^ k := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
            omega
          exact_mod_cast this
        linarith
      have h2k_negpow : (((2 ^ k : ℕ) : ℝ)) ^ (-c_U) ≤ (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by
        have hpos1 : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / 4 := by positivity
        have h1 : (((2 ^ k : ℕ) : ℝ)) ^ (-c_U) ≤ ((N : ℝ) ^ (1 / 2 : ℝ) / 4) ^ (-c_U) :=
          Real.rpow_le_rpow_of_nonpos hpos1 h2k_lb (by linarith)
        have h2 : ((N : ℝ) ^ (1 / 2 : ℝ) / 4) ^ (-c_U) =
            (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            ← Real.rpow_mul hN0.le, Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
          congr 2; ring
        linarith
      have hG_le : max (gowersPow r (8 * (K_B * N)) (fun u => gDyad k i₀ (u.val : ℤ))) 0 ≤
          max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by
        rw [hfn_eq, gowersPow_real_smul]
        have hLinv_pow : (L⁻¹) ^ (2 ^ r) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.2 hL_pos.le) (inv_le_one_of_one_le₀ hL_ge1)
        have hLinv_nn : 0 ≤ (L⁻¹) ^ (2 ^ r) := pow_nonneg (inv_nonneg.2 hL_pos.le) _
        have hbound_UR : gowersPow r (8 * (K_B * N))
            (fun u => Fur (fun n => ArithmeticFunction.vonMangoldt n) (b i₀) (P i₀) γ 0 a_k a'_k u.val) ≤
            max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by
          calc gowersPow r (8 * (K_B * N))
                (fun u => Fur (fun n => ArithmeticFunction.vonMangoldt n) (b i₀) (P i₀) γ 0 a_k a'_k u.val)
              ≤ C_U * (((2 ^ k : ℕ) : ℝ) / ((8 * (K_B * N) : ℕ) : ℝ)) ^ (r + 1) *
                  (((2 ^ k : ℕ) : ℝ)) ^ (-c_U) := hUR_k
            _ ≤ max C_U 0 * 1 * (((2 ^ k : ℕ) : ℝ)) ^ (-c_U) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                exact mul_le_mul (le_max_left _ _) hratio_pow (by positivity) (le_max_right _ _)
            _ = max C_U 0 * (((2 ^ k : ℕ) : ℝ)) ^ (-c_U) := by rw [mul_one]
            _ ≤ max C_U 0 * ((4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2))) :=
                mul_le_mul_of_nonneg_left h2k_negpow (le_max_right _ _)
            _ = max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by ring
        refine max_le ?_ (by positivity)
        have hpos_rhs : 0 ≤ max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := by positivity
        calc (L⁻¹) ^ (2 ^ r) * gowersPow r (8 * (K_B * N))
              (fun u => Fur (fun n => ArithmeticFunction.vonMangoldt n) (b i₀) (P i₀) γ 0 a_k a'_k u.val)
            ≤ (L⁻¹) ^ (2 ^ r) * (max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2))) :=
              mul_le_mul_of_nonneg_left hbound_UR hLinv_nn
          _ ≤ 1 * (max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2))) :=
              mul_le_mul_of_nonneg_right hLinv_pow hpos_rhs
          _ = max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2)) := one_mul _
      have hG_c1 : (max (gowersPow r (8 * (K_B * N)) (fun u => gDyad k i₀ (u.val : ℤ))) 0) ^ c₁ ≤
          (max C_U 0 * (4 : ℝ) ^ c_U) ^ c₁ * (N : ℝ) ^ (-δ₀) := by
        have h1 : (max (gowersPow r (8 * (K_B * N)) (fun u => gDyad k i₀ (u.val : ℤ))) 0) ^ c₁ ≤
            (max C_U 0 * (4 : ℝ) ^ c_U * (N : ℝ) ^ (-(c_U / 2))) ^ c₁ :=
          Real.rpow_le_rpow (le_max_right _ _) hG_le hc₁.le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN0.le _),
          ← Real.rpow_mul hN0.le] at h1
        have hexp : -(c_U / 2) * c₁ ≤ -δ₀ := by
          have hle1 : δ₀ ≤ c_U * c₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have h2 : (N : ℝ) ^ (-(c_U / 2) * c₁) ≤ (N : ℝ) ^ (-δ₀) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hexp
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hδ₀_le_c2 : δ₀ ≤ c₂ :=
        (min_le_left (min (c_U * c₁ / 2) c₂) (1 / 2)).trans (min_le_right (c_U * c₁ / 2) c₂)
      have hNc2 : (N : ℝ) ^ (-c₂) ≤ (N : ℝ) ^ (-δ₀) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hN_exp : (N : ℝ) * (N : ℝ) ^ (-δ₀) = (N : ℝ) ^ (1 - δ₀) := by
        rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
      calc ‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖
          ≤ C_PET * (H : ℝ) * (N : ℝ) *
              ((max (gowersPow r (8 * (K_B * N)) (fun u => gDyad k i₀ (u.val : ℤ))) 0) ^ c₁ +
                (N : ℝ) ^ (-c₂)) := hPET_k
        _ ≤ C_PET * (H : ℝ) * (N : ℝ) *
              ((max C_U 0 * (4 : ℝ) ^ c_U) ^ c₁ * (N : ℝ) ^ (-δ₀) + (N : ℝ) ^ (-δ₀)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hG_c1 hNc2) (by positivity)
        _ = C_PET * C_U' * (H : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-δ₀)) := by
            dsimp only [C_U']; ring
        _ = C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀) := by rw [hN_exp]
  -- Combine small part + sum over `Nat.log 2 B + 1 ≤ 2 * L` dyadic blocks, then multiply by `L^ℓ`
  have hlog2B_le : ((Nat.log 2 B + 1 : ℕ) : ℝ) ≤ 2 * L := by
    push_cast
    have hpow : (2 : ℝ) ^ (Nat.log 2 B) ≤ (B : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 B : ℝ) * Real.log 2 ≤ Real.log (B : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log (2 * (B : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hB1) (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
    have : (Nat.log 2 B : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 B : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
    dsimp only [L]
    linarith
  have hsum_split : (∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, g i ((x : ℤ) + (Q i).eval (h : ℤ))) =
      (∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) +
      ∑ k ∈ range (Nat.log 2 B + 1),
        ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ)) := by
    have h1 := Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun h hh => hsplit_pt x hx h hh
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    calc ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∑ k ∈ range (Nat.log 2 B + 1),
            ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))
        = ∑ x ∈ Icc 1 N, ∑ k ∈ range (Nat.log 2 B + 1), ∑ h ∈ Icc 1 H,
            ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ k ∈ range (Nat.log 2 B + 1), ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H,
            ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ)) :=
          Finset.sum_comm
  have hDyad_sum_bound : ‖∑ k ∈ range (Nat.log 2 B + 1),
      ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖ ≤
      2 * L * (C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by
    calc ‖∑ k ∈ range (Nat.log 2 B + 1),
            ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖
        ≤ ∑ k ∈ range (Nat.log 2 B + 1),
            ‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (Nat.log 2 B + 1), (C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀)) :=
          Finset.sum_le_sum hDyad_bound
      _ = ((Nat.log 2 B + 1 : ℕ) : ℝ) * (C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by
          simp
      _ ≤ (2 * L) * (C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀)) :=
          mul_le_mul_of_nonneg_right hlog2B_le (by positivity)
  have hLpow_abs : L ^ (ℓ + 1) ≤ C_log * (N : ℝ) ^ δ := hlog_abs N hN
  have hLpow_le : L ^ ℓ ≤ L ^ (ℓ + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hL_pos.le ℓ) hL_ge1
  have hN_final : (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ₀) = (N : ℝ) ^ (1 - δ) := by
    rw [← Real.rpow_add hN0]
    congr 1; dsimp only [δ]; ring
  rw [hcorr_eq, hsum_split, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hL_pos.le ℓ)]
  calc L ^ ℓ * ‖(∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))) +
          ∑ k ∈ range (Nat.log 2 B + 1),
            ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖
      ≤ L ^ ℓ * (‖∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gSmall i ((x : ℤ) + (Q i).eval (h : ℤ))‖ +
          ‖∑ k ∈ range (Nat.log 2 B + 1),
            ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, gDyad k i ((x : ℤ) + (Q i).eval (h : ℤ))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hL_pos.le ℓ)
    _ ≤ L ^ ℓ * ((H : ℝ) * (N : ℝ) ^ (1 - δ₀) +
          2 * L * (C_PET * C_U' * (H : ℝ) * (N : ℝ) ^ (1 - δ₀))) :=
        mul_le_mul_of_nonneg_left (add_le_add hSmall_bound hDyad_sum_bound) (pow_nonneg hL_pos.le ℓ)
    _ = (L ^ ℓ + L ^ (ℓ + 1) * (2 * C_PET * C_U')) * ((H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by
        rw [pow_succ]; ring
    _ ≤ (L ^ (ℓ + 1) + L ^ (ℓ + 1) * (2 * C_PET * C_U')) * ((H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by
        refine mul_le_mul_of_nonneg_right (add_le_add hLpow_le le_rfl) (by positivity)
    _ = L ^ (ℓ + 1) * (1 + 2 * C_PET * C_U') * ((H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by ring
    _ ≤ (C_log * (N : ℝ) ^ δ) * (1 + 2 * C_PET * C_U') * ((H : ℝ) * (N : ℝ) ^ (1 - δ₀)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLpow_abs (by positivity)) (by positivity)
    _ = C_tot * (H : ℝ) * ((N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ₀)) := by dsimp only [C_tot]; ring
    _ = C_tot * (H : ℝ) * (N : ℝ) ^ (1 - δ) := by rw [hN_final]

/-- **Unconditional `CorrBoundU` assembly (`corrBoundU_of_urUniform_and_KKL26`)**:
takes the minimum `δ` and maximum `C` over the finitely many nontrivial character tuples
`τ ∈ (tuplesT m).erase 0`. -/
theorem corrBoundU_of_urUniform_and_KKL26
    (hUR : type_of% @H4P.SpecHL.ur_uniform)
    (hKKL : KKL26_PolyPET)
    {ℓ : ℕ} (d : ℕ) (hd : 1 ≤ d) (Q : Fin ℓ → ℤ[X])
    (hQdeg : ∀ i, (Q i).natDegree ≤ d)
    (hQ : ∀ i i', i ≠ i' → (Q i).coeff d ≠ (Q i').coeff d)
    (P : Fin ℓ → ℤ[X]) (hP : ∀ i, 1 ≤ (P i).natDegree ∧ 0 < (P i).leadingCoeff)
    (b m : Fin ℓ → ℕ) (hb : ∀ i, 2 ≤ b i) (hm : ∀ i, 1 ≤ m i)
    (hcop : ∀ i, Nat.Coprime (m i) (b i - 1))
    (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) :
    CorrBoundU d Q P b m κ₁ κ₂ := by
  let S := (tuplesT m).erase (fun _ => 0)
  by_cases hS : S.Nonempty
  · have hchoice : ∀ τ : S, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ H : ℕ,
        κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
          ‖corrT Q P b m N H τ.1‖ ≤ C * H * (N : ℝ) ^ (1 - δ) :=
      fun τ => corr_single_tau_bound hUR hKKL d hd Q hQdeg hQ P hP b m hb hm hcop κ₁ κ₂ hκ₁ hκ τ.1 τ.2
    choose δ_f hδ_f C_f hC_f using hchoice
    let δ_min : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.2 hS) δ_f
    let C_max : ℝ := S.attach.sup' (Finset.attach_nonempty_iff.2 hS) (fun τ => max (C_f τ) 0)
    have hδ_min_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]
      intro τ _; exact hδ_f τ
    refine ⟨δ_min, hδ_min_pos, C_max, ?_⟩
    intro τ hτ N hN H hH1 hH2
    let τ' : S := ⟨τ, hτ⟩
    have hδ_le : δ_min ≤ δ_f τ' := Finset.inf'_le δ_f (mem_attach S τ')
    have hC_le : C_f τ' ≤ C_max :=
      (le_max_left _ _).trans (Finset.le_sup' (fun x : S => max (C_f x) 0) (mem_attach S τ'))
    have hC_max0 : 0 ≤ C_max :=
      (le_max_right (C_f τ') 0).trans (Finset.le_sup' (fun x : S => max (C_f x) 0) (mem_attach S τ'))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpow : (N : ℝ) ^ (1 - δ_f τ') ≤ (N : ℝ) ^ (1 - δ_min) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc ‖corrT Q P b m N H τ‖
        ≤ C_f τ' * (H : ℝ) * (N : ℝ) ^ (1 - δ_f τ') := hC_f τ' N hN H hH1 hH2
      _ ≤ C_max * (H : ℝ) * (N : ℝ) ^ (1 - δ_f τ') := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg H))
            (Real.rpow_nonneg (by positivity) _)
      _ ≤ C_max * (H : ℝ) * (N : ℝ) ^ (1 - δ_min) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_max0 (Nat.cast_nonneg H))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro τ hτ
    exfalso; rw [show (tuplesT m).erase (fun _ => 0) = ∅ from hS] at hτ; exact notMem_empty τ hτ

/-- **Corollary `cor:prime-tuples` (`H4P.SpecHL.prime_tuples`, exact frozen type)**
from `H4P.SpecHL.ur_uniform` and `KKL26_PolyPET` ([KKL26, Theorem 1.1]). -/
theorem prime_tuples_of_urUniform_and_KKL26
    (hUR : type_of% @H4P.SpecHL.ur_uniform)
    (hKKL : KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_corr fun d hd _ Q hQdeg hQ P hP b m hb hm hcop κ₁ κ₂ hκ₁ hκ =>
    corrBoundU_of_urUniform_and_KKL26 hUR hKKL d hd Q hQdeg hQ P hP b m hb hm hcop κ₁ κ₂ hκ₁ hκ

/-- **End-to-end Corollary `cor:prime-tuples` (`H4P.SpecHL.prime_tuples`, exact frozen type)**
directly from `CoreDualCorrInput` (4 core weights `{1, Λ, μ, λ}`) and `KKL26_PolyPET`. -/
theorem prime_tuples_of_coreDualCorr_and_KKL26
    (hCore : CoreDualCorrInput)
    (hKKL : KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_urUniform_and_KKL26 (ur_uniform_of_coreDualCorr hCore) hKKL

end H4P.HL.UR

#print axioms H4P.HL.UR.gowersPow_real_smul
#print axioms H4P.HL.UR.eval_poly_le
#print axioms H4P.HL.UR.card_x_shift_lt_le
#print axioms H4P.HL.UR.indicator_Icc_eq_sum_dyadic
#print axioms H4P.HL.UR.corr_single_tau_bound
#print axioms H4P.HL.UR.corrBoundU_of_urUniform_and_KKL26
#print axioms H4P.HL.UR.prime_tuples_of_urUniform_and_KKL26
#print axioms H4P.HL.UR.prime_tuples_of_coreDualCorr_and_KKL26
