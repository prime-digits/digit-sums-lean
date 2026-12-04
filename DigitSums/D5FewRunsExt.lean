import DigitSums.TheoremRFinal

/-!
# D5, Sections 11.8 and 12: the elementary lemmas of Theorems R^+ and R_Δ

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`.

* `prop_e19_obstruction` (Proposition `prop:e19-obstruction`) and `obstruction_primes_subset`:
  for `n ∈ 𝓕_Δ` no admissible `u` has `s(u) - s(n - u) = Δ`, except possibly `p = 2`.
* `lemma_e19_stuck` (Lemma `lem:e19-stuck`), in counting form: the number of `u < 2^λ` with fewer
  than `⌈ℓ/4⌉` stuck positions in a window of `ℓ` positions is at most
  `2^λ exp(-(⌈ℓ/4⌉ - 1)/6)`. The paper uses Hoeffding's inequality for adapted fair coins; here
  the same Chernoff-type bound is obtained from an explicit product weight whose sum over all
  `u < 2^λ` is exactly `2^λ` (`sum_prod_local_weights`), with the parameter `z = 1/2`.
* `lemma_e19_binom` (Lemma `lem:e19-binom`): `2^{-N} C(N, j) ≥ (2N+2)^{-1/2} exp(-d²/(N-|d|))`
  for `2j = N + d`, `|d| < N`.
* `lemma_e19_parity` (Lemma `lem:e19-parity`): for `n ∉ 𝓕_Δ`, at least `2^{L-4}` odd `u ≤ n` have
  `s(u) - s(n - u) ≡ Δ (mod 2)`.
* `lemma_e2c_collars` (Lemma `lem:e2c-collars`): collars with free ends; `card_not_InCplus_le`:
  the count `#(complement of 𝒞) ≤ r 2^{L-T}` stated before it.
* Towards Theorem `thm:e19-fewruns` (not completed): `pattern_count_offset` (one pattern with the
  offset, from `pattern_count` of Theorem R applied to `D - Δ` and `lemma_e19_binom`) and
  `count_good_D` (the good classes `D ≡ Δ (mod 2)`, from `lemma_e19_parity`). Theorem R_Δ itself
  and Theorem R^+ are not formalized here.
-/

namespace DigitSums

open Finset Real

/-! ## Proposition `prop:e19-obstruction` -/

/-- The family `𝓕_Δ = {2^k - 1 : k ≥ 1, k ≢ Δ (mod 2)} ∪ {2^k : k ≥ 1, k ≡ Δ (mod 2)}`. -/
def InFDelta (Δ : ℤ) (n : ℕ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ ¬ Even ((k : ℤ) - Δ) ∧ n = 2 ^ k - 1) ∨
  (∃ k : ℕ, 1 ≤ k ∧ Even ((k : ℤ) - Δ) ∧ n = 2 ^ k)

/-- For `n = 2^k - 1` and `u ≤ n`: `D(u) = 2 s(u) - k`. -/
theorem D_mersenne {k u : ℕ} (hu : u ≤ 2 ^ k - 1) :
    Dfun (2 ^ k - 1) u = 2 * (s u : ℤ) - k := by
  have h := s_add_eq_of_add_eq_two_pow_sub_one (k := k) (a := u) (b := 2 ^ k - 1 - u) (by omega)
  unfold Dfun; omega

/-- For `n = 2^k` and odd `u < n`: `D(u) = 2 s(u) - k - 1`. -/
theorem D_two_pow_odd {k u : ℕ} (hu : u < 2 ^ k) (hodd : u % 2 = 1) :
    Dfun (2 ^ k) u = 2 * (s u : ℤ) - k - 1 := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hu; omega
    · exact h
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨x, hx⟩ : ∃ x, 2 ^ k - 1 - u = 2 * x := ⟨(2 ^ k - 1 - u) / 2, by omega⟩
  have h := s_add_eq_of_add_eq_two_pow_sub_one (k := k) (a := u) (b := 2 ^ k - 1 - u) (by omega)
  have hnu : 2 ^ k - u = 2 * x + 1 := by omega
  have hs : s (2 ^ k - u) = s (2 * x) + 1 := by rw [hnu, s_two_mul_add_one, s_two_mul]
  rw [hx] at h
  unfold Dfun; rw [hs]; omega

/-- **Proposition `prop:e19-obstruction`** (D5 §12, label `prop:e19-obstruction`).
(a) If `n = 2^k - 1` with `k ≥ 1`, `k ≢ Δ (mod 2)`, no `u ≤ n` has `D(u) = Δ` (the paper:
`1 ≤ u ≤ n - 1`; the statement here is for all `0 ≤ u ≤ n`).
(b) If `n = 2^k` with `k ≥ 1`, `k ≡ Δ (mod 2)`: no odd `u < n` has `D(u) = Δ`; the only prime
`p < n` with `D(p) = Δ` can be `p = 2`; and `2 < n ∧ D(2) = Δ` holds exactly when `k ≥ 2` and
`Δ = 2 - k`. -/
theorem prop_e19_obstruction (Δ : ℤ) (n : ℕ) :
    (∀ k : ℕ, 1 ≤ k → ¬ Even ((k : ℤ) - Δ) → n = 2 ^ k - 1 → ∀ u, u ≤ n → Dfun n u ≠ Δ) ∧
    (∀ k : ℕ, 1 ≤ k → Even ((k : ℤ) - Δ) → n = 2 ^ k →
      (∀ u, u < n → u % 2 = 1 → Dfun n u ≠ Δ) ∧
      (∀ p, p.Prime → p < n → Dfun n p = Δ → p = 2) ∧
      ((2 < n ∧ Dfun n 2 = Δ) ↔ (2 ≤ k ∧ Δ = 2 - k))) := by
  refine ⟨?_, ?_⟩
  · intro k _ hpar hn u hu hD
    subst hn
    rw [D_mersenne hu] at hD
    exact hpar ⟨(k : ℤ) - s u, by omega⟩
  · intro k hk hpar hn
    subst hn
    have hodd : ∀ u, u < 2 ^ k → u % 2 = 1 → Dfun (2 ^ k) u ≠ Δ := by
      intro u hu hu2 hD
      rw [D_two_pow_odd hu hu2] at hD
      obtain ⟨r, hr⟩ := hpar
      omega
    refine ⟨hodd, ?_, ?_⟩
    · intro p hp hpn hD
      rcases hp.eq_two_or_odd with h | h
      · exact h
      · exact absurd hD (hodd p hpn h)
    · have h22 : (2 : ℕ) ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hs2 : s (2 ^ k - 2) = k - 1 := by
        have := s_add_eq_of_add_eq_two_pow_sub_one (k := k) (a := 1) (b := 2 ^ k - 2) (by omega)
        rw [s_one] at this; omega
      have hD2 : Dfun (2 ^ k) 2 = 2 - k := by
        unfold Dfun
        rw [hs2, show (2 : ℕ) = 2 * 1 from rfl, s_two_mul, s_one]
        push_cast [Nat.cast_sub hk]; ring
      rw [hD2]
      constructor
      · rintro ⟨hlt, heq⟩
        refine ⟨?_, heq.symm⟩
        by_contra h
        have : k = 1 := by omega
        subst this; norm_num at hlt
      · rintro ⟨hk2, heq⟩
        refine ⟨?_, heq.symm⟩
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2

/-- Consequence of Proposition `prop:e19-obstruction` used after Theorem `thm:e19-fewruns`: for
`n ∈ 𝓕_Δ` the primes `p < n` with `D(p) = Δ` are among `{2}`, so the sum of `log p` over them is at
most `log 2`. -/
theorem obstruction_primes_subset {Δ : ℤ} {n : ℕ} (hF : InFDelta Δ n) :
    (range n).filter (fun p => p.Prime ∧ Dfun n p = Δ) ⊆ {2} := by
  intro p hp
  simp only [mem_filter, mem_range] at hp
  obtain ⟨hpn, hpr, hD⟩ := hp
  rw [mem_singleton]
  rcases hF with ⟨k, hk, hpar, hn⟩ | ⟨k, hk, hpar, hn⟩
  · exact absurd hD ((prop_e19_obstruction Δ n).1 k hk hpar hn p hpn.le)
  · exact ((prop_e19_obstruction Δ n).2 k hk hpar hn).2.1 p hpr hpn hD

theorem obstruction_log_sum {Δ : ℤ} {n : ℕ} (hF : InFDelta Δ n) :
    ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Dfun n p = Δ), Real.log p ≤ Real.log 2 := by
  calc ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Dfun n p = Δ), Real.log p
      ≤ ∑ p ∈ ({2} : Finset ℕ), Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg (obstruction_primes_subset hF)
        intro p _ _
        exact Real.log_natCast_nonneg p
    _ = Real.log 2 := by simp

/-! ## Lemma `lem:e19-binom` -/

/-- `C(N, j₀) ρ^t ≤ C(N, j₀ + t)` for `ρ = (N - m)/(N + m)`, `j₀ = ⌈N/2⌉`, `j₀ + t ≤ (N + m)/2`. -/
theorem choose_ratio_lower {N m : ℕ} (hmN : m < N) :
    ∀ t : ℕ, 2 * ((N + 1) / 2 + t) ≤ N + m →
      (N.choose ((N + 1) / 2) : ℝ) * (((N : ℝ) - m) / (N + m)) ^ t ≤
        N.choose ((N + 1) / 2 + t) := by
  have hNm : (0 : ℝ) < (N : ℝ) + m := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hρ0 : (0 : ℝ) ≤ ((N : ℝ) - m) / (N + m) := by
    apply div_nonneg _ hNm.le
    have : (m : ℝ) < N := by exact_mod_cast hmN
    linarith
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    set k := (N + 1) / 2 + t with hk
    have hkN : k < N := by omega
    have hrec := Nat.choose_succ_right_eq N k
    have hrecR : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hrec
      push_cast [Nat.cast_sub hkN.le] at this
      exact this
    have hi : 2 * ((k : ℝ) + 1) ≤ N + m := by
      have : 2 * (k + 1) ≤ N + m := by omega
      exact_mod_cast this
    have hratio : (((N : ℝ) - m) / (N + m)) * ((k : ℝ) + 1) ≤ (N : ℝ) - k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNm]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hC0 : (0 : ℝ) ≤ N.choose k := Nat.cast_nonneg _
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have step : (N.choose k : ℝ) * (((N : ℝ) - m) / (N + m)) ≤ N.choose (k + 1) := by
      apply le_of_mul_le_mul_right _ hk1
      rw [hrecR, mul_assoc]
      exact mul_le_mul_of_nonneg_left hratio hC0
    rw [show (N + 1) / 2 + (t + 1) = k + 1 by omega, pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hρ0).trans step

/-- **Lemma `lem:e19-binom`** (D5 §12.1, label `lem:e19-binom`): for integers `N ≥ 1` and `d`
with `|d| < N` and `d ≡ N (mod 2)`, `Pr(S_N = d) ≥ (2N+2)^{-1/2} exp(-d²/(N - |d|))`, where
`Pr(S_N = d) = 2^{-N} C(N, j)` with `2j = N + d` (`j` = number of `+1` signs). -/
theorem lemma_e19_binom {N j : ℕ} {d : ℤ} (hN : 1 ≤ N) (hd : |d| < N)
    (hj : (2 * j : ℤ) = N + d) :
    1 / Real.sqrt (2 * N + 2) * Real.exp (-((d : ℝ) ^ 2) / (N - |(d : ℝ)|)) ≤
      (N.choose j : ℝ) / 2 ^ N := by
  set m := d.natAbs with hm
  have hdm : |d| = (m : ℤ) := Int.abs_eq_natAbs d
  have hdmR : |(d : ℝ)| = (m : ℝ) := by
    rw [← Int.cast_abs, hdm]; simp
  have hd2 : (d : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [← sq_abs, hdmR]
  have hmN : m < N := by omega
  -- reduce to `j' = (N + m)/2`
  have hpar : (N + m) % 2 = 0 := by
    rcases Int.natAbs_eq d with h | h <;> omega
  have hjj : N.choose j = N.choose ((N + m) / 2) := by
    rcases Int.natAbs_eq d with h | h
    · congr 1; omega
    · rw [← Nat.choose_symm (by omega : j ≤ N)]; congr 1; omega
  rw [hjj, hd2, hdmR]
  obtain ⟨t, ht⟩ : ∃ t, (N + m) / 2 = (N + 1) / 2 + t := ⟨(N + m) / 2 - (N + 1) / 2, by omega⟩
  have h2t : 2 * t ≤ m := by omega
  have hcl := choose_ratio_lower hmN t (by omega)
  rw [← ht] at hcl
  have hcen := central_lower hN
  have hNmR : (0 : ℝ) < (N : ℝ) - m := by
    have : (m : ℝ) < N := by exact_mod_cast hmN
    linarith
  have hNm : (0 : ℝ) < (N : ℝ) + m := by positivity
  -- `ρ ≥ exp(-2m/(N-m))`
  have hρ : Real.exp (-(2 * (m : ℝ) / (N - m))) ≤ ((N : ℝ) - m) / (N + m) := by
    have h1 := Real.add_one_le_exp (2 * (m : ℝ) / (N - m))
    have h2 : 2 * (m : ℝ) / (N - m) + 1 = (N + m) / (N - m) := by field_simp; ring
    rw [h2] at h1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hNmR hNm), inv_div]
    exact h1
  have hρt : Real.exp (-((m : ℝ) ^ 2) / (N - m)) ≤ (((N : ℝ) - m) / (N + m)) ^ t := by
    calc Real.exp (-((m : ℝ) ^ 2) / (N - m)) ≤ Real.exp (t * (-(2 * (m : ℝ) / (N - m)))) := by
          apply Real.exp_le_exp.2
          rw [neg_div, mul_neg, neg_le_neg_iff, mul_div_assoc', div_le_div_iff_of_pos_right hNmR]
          have : (2 * t : ℝ) ≤ m := by exact_mod_cast h2t
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
      _ = Real.exp (-(2 * (m : ℝ) / (N - m))) ^ t := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hρ t
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  calc 1 / Real.sqrt (2 * N + 2) * Real.exp (-((m : ℝ) ^ 2) / (N - m))
      ≤ (N.choose ((N + 1) / 2) : ℝ) / 2 ^ N * (((N : ℝ) - m) / (N + m)) ^ t :=
        mul_le_mul hcen hρt (Real.exp_pos _).le (by positivity)
    _ = ((N.choose ((N + 1) / 2) : ℝ) * (((N : ℝ) - m) / (N + m)) ^ t) / 2 ^ N := by ring
    _ ≤ (N.choose ((N + m) / 2) : ℝ) / 2 ^ N := div_le_div_of_nonneg_right hcl h2N.le

/-! ## Lemma `lem:e19-stuck` -/

/-- A product of weights, the `j`-th depending only on the bits `0, …, j` and averaging to `1`
over the bit `j`, sums to `2^k` over `u < 2^k`. -/
theorem sum_prod_local_weights (f : ℕ → ℕ → ℝ)
    (hloc : ∀ j u, f j u = f j (u % 2 ^ (j + 1)))
    (havg : ∀ j v, v < 2 ^ j → f j v + f j (v + 2 ^ j) = 2) :
    ∀ k : ℕ, ∑ u ∈ range (2 ^ k), ∏ j ∈ range k, f j u = 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hlow : ∀ u < 2 ^ k, ∀ j < k, f j (2 ^ k + u) = f j u := by
      intro u _ j hj
      rw [hloc j (2 ^ k + u), hloc j u]
      congr 1
      obtain ⟨c, hc⟩ : 2 ^ (j + 1) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
      rw [hc, add_comm, Nat.add_mul_mod_self_left]
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ u ∈ range (2 ^ k), (∏ j ∈ range (k + 1), f j u) +
        ∏ j ∈ range (k + 1), f j (2 ^ k + u) = 2 * ∏ j ∈ range k, f j u := by
      intro u hu
      rw [mem_range] at hu
      rw [prod_range_succ, prod_range_succ,
        prod_congr rfl (fun j hj => hlow u hu j (mem_range.1 hj)), ← mul_add, add_comm (2 ^ k) u,
        havg k u hu]
      ring
    rw [sum_congr rfl h2, ← mul_sum, ih]
    ring

/-- The carry `c_j` depends only on the bits of `u` below `j`. -/
theorem carry_eq_of_bits_below {m u u' j : ℕ} (h : ∀ i < j, bit u' i = bit u i) :
    carry m u' j = carry m u j :=
  carry_congr_of_free_bits (L := j) (fun i hi _ => h i hi) j le_rfl

/-- The weight of position `j` in the proof of `lem:e19-stuck`: for a free position `j` of the
range `[w, w + ℓ - 1)`, `4/3` if position `j + 1` will be free and `2/3` if it will be stuck;
otherwise `1`. (This is `2 z^{X_j}/(1+z)` with `z = 1/2`.) -/
noncomputable def stuckWeight (m w ℓ j u : ℕ) : ℝ :=
  if j ∈ Ico w (w + ℓ - 1) ∧ carry m u j = bit m j then
    (if bit u j = bit m (j + 1) then 4 / 3 else 2 / 3) else 1

theorem stuckWeight_pos (m w ℓ j u : ℕ) : 0 < stuckWeight m w ℓ j u := by
  unfold stuckWeight; split_ifs <;> norm_num

theorem sum_prod_stuckWeight (m w ℓ k : ℕ) :
    ∑ u ∈ range (2 ^ k), ∏ j ∈ range k, stuckWeight m w ℓ j u = 2 ^ k := by
  apply sum_prod_local_weights
  · intro j u
    have hb : ∀ i < j + 1, bit (u % 2 ^ (j + 1)) i = bit u i := fun i hi => bit_mod_two_pow hi
    unfold stuckWeight
    rw [carry_eq_of_bits_below (u := u) (u' := u % 2 ^ (j + 1)) (fun i hi => hb i (by omega)),
      hb j (by omega)]
  · intro j v hv
    have hc : carry m (v + 2 ^ j) j = carry m v j := by
      apply carry_eq_of_bits_below
      intro i hi
      have := bit_add_mul_lt (r := v) (q := 1) hi
      rwa [mul_one] at this
    have h1 : bit (v + 2 ^ j) j = 1 := by
      have := bit_add_mul_ge (r := v) (q := 1) hv le_rfl
      rw [mul_one] at this; rw [this]; simp [bit]
    have h0 : bit v j = 0 := by
      unfold bit; rw [Nat.div_eq_of_lt hv]
    have hb := bit_le_one m (j + 1)
    unfold stuckWeight
    rw [hc, h1, h0]
    by_cases hfree : j ∈ Ico w (w + ℓ - 1) ∧ carry m v j = bit m j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfree), ite_eq_left_of_eq_true _ _ (eq_true hfree)]
      rcases (by omega : bit m (j + 1) = 0 ∨ bit m (j + 1) = 1) with h | h <;> rw [h] <;> norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfree), ite_eq_right_of_eq_false _ _ (eq_false hfree)]; norm_num

theorem exp_neg_sixth_ge : (27 / 32 : ℝ) ≤ Real.exp (-(1 / 6)) := by
  have h := Real.exp_bound (x := 1 / 6) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num
  linarith [h.2]

/-- **Lemma `lem:e19-stuck`** (D5 §12.1, label `lem:e19-stuck`), counting form: let `λ ≥ 1`, `m`
any integer (the paper: `0 ≤ m < 2^λ`; not needed here), and a window `[w, w + ℓ)` of `ℓ ≥ 1`
consecutive positions in `{0, …, λ - 1}`. Then the number of `u < 2^λ` whose chain (Lemma
`lem:chain`, with this `m`) has fewer than `⌈ℓ/4⌉ = ⌊(ℓ+3)/4⌋` stuck positions in the window is
at most `2^λ exp(-(⌈ℓ/4⌉ - 1)/6)`; that is, `Pr(N₁ < ⌈ℓ/4⌉) ≤ exp(-(⌈ℓ/4⌉ - 1)/6)` for uniform
`u`. -/
theorem lemma_e19_stuck {lam m w ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hw : w + ℓ ≤ lam) :
    (((range (2 ^ lam)).filter (fun u =>
        ((Ico w (w + ℓ)).filter (fun j => carry m u j ≠ bit m j)).card < (ℓ + 3) / 4)).card : ℝ)
      ≤ 2 ^ lam * Real.exp (-((((ℓ + 3) / 4 : ℕ) : ℝ) - 1) / 6) := by
  classical
  set M := (ℓ + 3) / 4 with hM
  have hM1 : 1 ≤ M := by omega
  set R := Ico w (w + ℓ - 1) with hR
  set Bad := (range (2 ^ lam)).filter (fun u =>
    ((Ico w (w + ℓ)).filter (fun j => carry m u j ≠ bit m j)).card < M)
  set c : ℝ := (4 / 3 : ℝ) ^ (ℓ - M) * (1 / 2 : ℝ) ^ (M - 1) with hc
  have hcpos : 0 < c := by positivity
  -- the pointwise lower bound on `Bad`
  have hlow : ∀ u ∈ Bad, c ≤ ∏ j ∈ range lam, stuckWeight m w ℓ j u := by
    intro u hu
    simp only [Bad, mem_filter, mem_range] at hu
    obtain ⟨-, hN⟩ := hu
    set N1 := ((Ico w (w + ℓ)).filter (fun j => carry m u j ≠ bit m j)).card
    set a : ℕ → ℝ := fun j => if j ∈ R ∧ carry m u j = bit m j then 4 / 3 else 1
    set b : ℕ → ℝ := fun j => if j ∈ R ∧ carry m u (j + 1) ≠ bit m (j + 1) then 1 / 2 else 1
    have hab : ∀ j, a j * b j ≤ stuckWeight m w ℓ j u := by
      intro j
      have hstep : carry m u (j + 1) =
          if carry m u j = bit m j then bit u j else carry m u j := rfl
      simp only [a, b, stuckWeight, ← hR, hstep]
      by_cases hRj : j ∈ R
      · by_cases hf : carry m u j = bit m j
        · by_cases hx : bit u j = bit m (j + 1)
          · simp [hRj, hf, hx]
          · simp [hRj, hf, hx]; norm_num
        · simp [hRj, hf]; split_ifs <;> norm_num
      · simp [hRj]
    have hprod : (∏ j ∈ range lam, a j) * ∏ j ∈ range lam, b j ≤
        ∏ j ∈ range lam, stuckWeight m w ℓ j u := by
      rw [← prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro j _; simp only [a, b]; split_ifs <;> norm_num
      · intro j _; exact hab j
    -- the counts
    set F := ((range lam).filter (fun j => j ∈ R ∧ carry m u j = bit m j)).card
    set S := ((range lam).filter (fun j => j ∈ R ∧ carry m u (j + 1) ≠ bit m (j + 1))).card
    have hA : ∏ j ∈ range lam, a j = (4 / 3 : ℝ) ^ F := by
      simp only [a]; rw [prod_ite, prod_const, prod_const_one, mul_one]
    have hB : ∏ j ∈ range lam, b j = (1 / 2 : ℝ) ^ S := by
      simp only [b]; rw [prod_ite, prod_const, prod_const_one, mul_one]
    have hFR : (range lam).filter (fun j => j ∈ R ∧ carry m u j = bit m j) =
        R.filter (fun j => carry m u j = bit m j) := by
      ext j; simp only [mem_filter, mem_range, hR, mem_Ico]; constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
    have hRcard : R.card = ℓ - 1 := by simp [hR]; omega
    have hsplit := card_filter_add_card_filter_not (s := R)
      (fun j => carry m u j = bit m j)
    have hstR : (R.filter (fun j => ¬ carry m u j = bit m j)).card ≤ N1 := by
      apply card_le_card
      intro j hj
      simp only [mem_filter, hR, mem_Ico] at hj ⊢
      exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
    have hF : ℓ - M ≤ F := by
      have : F = (R.filter (fun j => carry m u j = bit m j)).card := by rw [← hFR]
      omega
    have hS : S ≤ M - 1 := by
      have : S ≤ N1 := by
        apply card_le_card_of_injOn (fun j => j + 1)
        · intro j hj
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, hR, mem_Ico] at hj
          simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
          exact ⟨⟨by omega, by omega⟩, hj.2.2⟩
        · intro i _ j _ h; simp only at h; omega
      omega
    calc c ≤ (4 / 3 : ℝ) ^ F * (1 / 2 : ℝ) ^ S := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hF)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS) (by positivity) (by positivity)
      _ = (∏ j ∈ range lam, a j) * ∏ j ∈ range lam, b j := by rw [hA, hB]
      _ ≤ _ := hprod
  have hsum : (Bad.card : ℝ) * c ≤ 2 ^ lam := by
    calc (Bad.card : ℝ) * c = ∑ _u ∈ Bad, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Bad, ∏ j ∈ range lam, stuckWeight m w ℓ j u := sum_le_sum hlow
      _ ≤ ∑ u ∈ range (2 ^ lam), ∏ j ∈ range lam, stuckWeight m w ℓ j u := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro u _ _
          exact (prod_pos (fun j _ => stuckWeight_pos m w ℓ j u)).le
      _ = 2 ^ lam := sum_prod_stuckWeight m w ℓ lam
  -- `1 ≤ exp(-(M-1)/6) c`
  have hE : 1 ≤ Real.exp (-(((M : ℕ) : ℝ) - 1) / 6) * c := by
    have hcast : ((M : ℕ) : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM1]; simp
    have h1 : Real.exp (-(((M : ℕ) : ℝ) - 1) / 6) = Real.exp (-(1 / 6)) ^ (M - 1) := by
      rw [← Real.exp_natCast_mul, hcast]; congr 1; ring
    have h2 : (32 / 27 : ℝ) ^ (M - 1) ≤ c := by
      have hle : 3 * (M - 1) ≤ ℓ - M := by omega
      calc (32 / 27 : ℝ) ^ (M - 1) = (4 / 3 : ℝ) ^ (3 * (M - 1)) * (1 / 2 : ℝ) ^ (M - 1) := by
            rw [pow_mul, ← mul_pow]; norm_num
        _ ≤ c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
    have h3 : (27 / 32 : ℝ) ^ (M - 1) ≤ Real.exp (-(1 / 6)) ^ (M - 1) :=
      pow_le_pow_left₀ (by norm_num) exp_neg_sixth_ge _
    rw [h1]
    calc (1 : ℝ) = (27 / 32 : ℝ) ^ (M - 1) * (32 / 27 : ℝ) ^ (M - 1) := by
          rw [← mul_pow]; norm_num
      _ ≤ Real.exp (-(1 / 6)) ^ (M - 1) * c := mul_le_mul h3 h2 (by positivity) (by positivity)
  have : (Bad.card : ℝ) * c ≤ (2 ^ lam * Real.exp (-(((M : ℕ) : ℝ) - 1) / 6)) * c := by
    calc (Bad.card : ℝ) * c ≤ 2 ^ lam := hsum
      _ ≤ 2 ^ lam * (Real.exp (-(((M : ℕ) : ℝ) - 1) / 6) * c) := by
          have : (0 : ℝ) ≤ 2 ^ lam := by positivity
          nlinarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hcpos

/-! ## Lemma `lem:e19-parity` -/

theorem even_sub_flip {a b Δ : ℤ} (h : Even a ↔ ¬ Even b) : Even (a - Δ) ↔ ¬ Even (b - Δ) := by
  rw [Int.even_sub, Int.even_sub]; tauto

theorem even_sub_of {D Δ : ℤ} {c : ℕ} (hE : Even D ↔ Even c) (hc : Even ((c : ℤ) - Δ)) :
    Even (D - Δ) := by
  rw [Int.even_sub] at hc ⊢
  rw [hE, ← hc, Int.even_natCast]

/-- **The core of Lemma `lem:parity`, class of `Δ`** (copy of `parity_core`): with `a ≥ 1` the length of the lowest run of `n`
(digit `b₁`), `a + 2 ≤ L`, `m` the digit of `n` at `a + 1`, a set `T` of values of the bits
`(u_a, u_{a+1})` with an involution `τ` that flips the status of position `a + 1` and keeps
`c_{a+2}`, and `N` values of the high part for which `u ≤ n`: at least `2^{a-1} |T| N / 2` odd
`u ≤ n` have `s(u) - s(n - u) ≡ Δ (mod 2)`. -/
theorem parity_core_D (Δ : ℤ) {n L a b₁ : ℕ} (hnL : n < 2 ^ L) (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hb₁ : b₁ ≤ 1) (hrun : ∀ j < a, bit n j = b₁) (hba : bit n a = 1 - b₁)
    (Tv : Finset ℕ) (τ : ℕ → ℕ) (hT4 : ∀ t ∈ Tv, t < 4) (hτT : ∀ t ∈ Tv, τ t ∈ Tv)
    (hττ : ∀ t ∈ Tv, τ (τ t) = t)
    (hflip : ∀ t ∈ Tv, (t % 2 = bit n (a + 1) ↔ ¬ (τ t % 2 = bit n (a + 1))))
    (hnext : ∀ t ∈ Tv, nextc (bit n (a + 1)) t = nextc (bit n (a + 1)) (τ t))
    (N : ℕ) (hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < N, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n) :
    2 ^ (a - 1) * (Tv.card * N) ≤
      2 * ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))).card := by
  classical
  set Dom := (range (2 ^ (a - 1))) ×ˢ (Tv ×ˢ range N)
  set g : ℕ × ℕ × ℕ → ℕ := fun x => (2 * x.1 + 1) + 2 ^ a * (x.2.1 + 4 * x.2.2)
  set σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.1, τ x.2.1, x.2.2)
  set P : ℕ × ℕ × ℕ → Prop := fun x => Even ((s (g x) : ℤ) - s (n - g x) - Δ)
  have hlo : ∀ i < 2 ^ (a - 1), 2 * i + 1 < 2 ^ a := by
    intro i hi
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hmemD : ∀ x ∈ Dom, x.1 < 2 ^ (a - 1) ∧ x.2.1 ∈ Tv ∧ x.2.2 < N := by
    intro x hx; simp only [Dom, mem_product, mem_range] at hx; exact hx
  -- the set of stuck positions changes exactly at `a + 1`
  have hflipP : ∀ x ∈ Dom, P (σ x) ↔ ¬ P x := by
    intro x hx
    obtain ⟨hi, ht, hh⟩ := hmemD x hx
    have ht4 := hT4 _ ht
    have hτt := hτT _ ht
    have hτ4 := hT4 _ hτt
    set u := g x
    set u' := g (σ x)
    have hu : u ≤ n := hle _ hi _ ht _ hh
    have hu' : u' ≤ n := hle _ hi _ hτt _ hh
    obtain ⟨hca, hca1, hca2⟩ := carry_shape (h := x.2.2) ha1 hb₁ hrun hba hi ht4
    obtain ⟨hca', hca1', hca2'⟩ := carry_shape (h := x.2.2) ha1 hb₁ hrun hba hi hτ4
    -- carries at and below `a`
    have hlowbits : ∀ j < a, bit u' j = bit u j := by
      intro j hj
      simp only [u, u', g, σ]
      rw [bit_add_mul_lt hj, bit_add_mul_lt hj]
    have hlow := carry_congr_of_free_bits (M := n) (x := u) (x' := u') (L := a)
      (fun j hj _ => hlowbits j hj)
    -- carries from `a + 2` on
    have hhigh : ∀ j, a + 2 ≤ j → carry n u j = carry n u' j := by
      apply carry_congr_above
      · simp only [u, u', g, σ]; rw [hca2, hca2', hnext _ ht]
      · intro j hj
        simp only [u, u', g, σ]
        rw [bit_shape_high (hlo _ hi) ht4 hj, bit_shape_high (hlo _ hi) hτ4 hj]
    have hP := even_D_iff (L := L) hnL hu
    have hP' := even_D_iff (L := L) hnL hu'
    simp only [P]
    apply even_sub_flip
    rw [hP', hP]
    apply card_parity_flip (x := a + 1)
    · intro j hj
      simp only [mem_filter, mem_range]
      rcases lt_trichotomy j a with hja | rfl | hja
      · rw [hlow j hja.le]
      · simp only [u', u, g, σ] at hca hca' ⊢
        rw [hca, hca', hba]
      · have : a + 2 ≤ j := by omega
        rw [hhigh j this]
    · simp only [mem_filter, mem_range]
      simp only [u', u, g, σ] at hca1 hca1' ⊢
      rw [hca1, hca1']
      have hf := hflip _ ht
      have hL1 : a + 1 < L := by omega
      simp only [hL1, true_and, ne_eq, not_not]
      exact hf.symm
  have hσD : ∀ x ∈ Dom, σ x ∈ Dom := by
    intro x hx
    obtain ⟨hi, ht, hh⟩ := hmemD x hx
    simp only [Dom, σ, mem_product, mem_range]
    exact ⟨hi, hτT _ ht, hh⟩
  have hσσ : ∀ x ∈ Dom, σ (σ x) = x := by
    intro x hx
    obtain ⟨-, ht, -⟩ := hmemD x hx
    simp only [σ, hττ _ ht]
  have hhalf := two_mul_card_filter_of_involution Dom σ P hσD hσσ hflipP
  -- the even ones inject into the target
  have hinj : (Dom.filter P).card ≤
      ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hi, ht, hh⟩ := hmemD x hx.1
      have hu : g x ≤ n := hle _ hi _ ht _ hh
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      have hodd : g x = 2 * (x.1 + 2 ^ (a - 1) * (x.2.1 + 4 * x.2.2)) + 1 := by
        simp only [g]; rw [h2a]; ring
      refine ⟨mem_range.2 (by omega), by omega, hx.2⟩
    · intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      obtain ⟨hi, ht, hh⟩ := hmemD x hx.1
      obtain ⟨hi', ht', hh'⟩ := hmemD y hy.1
      have hx4 := hT4 _ ht
      have hy4 := hT4 _ ht'
      simp only [g] at hxy
      have hm := congrArg (· % 2 ^ a) hxy
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlo _ hi),
        Nat.mod_eq_of_lt (hlo _ hi')] at hm
      have hd := congrArg (· / 2 ^ a) hxy
      simp only [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a),
        Nat.div_eq_of_lt (hlo _ hi), Nat.div_eq_of_lt (hlo _ hi'), zero_add] at hd
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at hm hd hx4 hy4 ⊢
      ext <;> simp only <;> omega
  have hcardD : Dom.card = 2 ^ (a - 1) * (Tv.card * N) := by
    simp only [Dom, card_product, card_range]
  omega

/-! ### Lemma `lem:parity` -/

/-- The target set: odd `u ≤ n` with `s(u) - s(n - u) ≡ Δ (mod 2)`. -/
def parTargetD (n : ℕ) (Δ : ℤ) : Finset ℕ :=
  (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))

/-- If every odd `u < 2^k` is in the target, it has at least `2^{k-1}` elements. -/
theorem card_odd_le_D {Δ : ℤ} {n k : ℕ} (hk : 1 ≤ k)
    (hP : ∀ u, u < 2 ^ k → u % 2 = 1 → u ≤ n ∧ Even ((s u : ℤ) - s (n - u) - Δ)) :
    2 ^ (k - 1) ≤ (parTargetD n Δ).card := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  calc 2 ^ (k - 1) = (range (2 ^ (k - 1))).card := by simp
    _ ≤ (parTargetD n Δ).card := by
      apply card_le_card_of_injOn (fun i => 2 * i + 1)
      · intro i hi
        simp only [coe_range, Set.mem_Iio] at hi
        have h := hP (2 * i + 1) (by omega) (by omega)
        simp only [parTargetD, coe_filter, mem_range, Set.mem_ofPred_eq]
        exact ⟨by omega, by omega, h.2⟩
      · intro i _ j _ h; simp only at h; omega

/-- The application of `parity_core`, for both sizes of `L - a`. -/
theorem parity_apply_D (Δ : ℤ) {n L a b₁ : ℕ} (hnL : n < 2 ^ L) (hlow : 2 ^ (L - 1) ≤ n) (ha1 : 1 ≤ a)
    (haL : a + 2 ≤ L) (hb₁ : b₁ ≤ 1) (hrun : ∀ j < a, bit n j = b₁) (hba : bit n a = 1 - b₁)
    (Tv : Finset ℕ) (τ : ℕ → ℕ) (hT2 : Tv.card = 2) (hT4 : ∀ t ∈ Tv, t < 4)
    (hτT : ∀ t ∈ Tv, τ t ∈ Tv) (hττ : ∀ t ∈ Tv, τ (τ t) = t)
    (hflip : ∀ t ∈ Tv, (t % 2 = bit n (a + 1) ↔ ¬ (τ t % 2 = bit n (a + 1))))
    (hnext : ∀ t ∈ Tv, nextc (bit n (a + 1)) t = nextc (bit n (a + 1)) (τ t))
    (hedge : a + 2 = L → ∀ t ∈ Tv, nextc (bit n (a + 1)) t = 0) :
    2 ^ L ≤ 16 * (parTargetD n Δ).card := by
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hlo : ∀ i < 2 ^ (a - 1), 2 * i + 1 < 2 ^ a := fun i hi => by omega
  rcases (by omega : a + 3 ≤ L ∨ a + 2 = L) with h3 | h2
  · set N := n / 2 ^ (a + 2)
    have hN : 2 ^ (L - a - 3) ≤ N := by
      apply (Nat.le_div_iff_mul_le (by positivity)).2
      rw [← pow_add, show L - a - 3 + (a + 2) = L - 1 by omega]; exact hlow
    have hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < N, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n := by
      intro i hi t ht h hh
      have hiA := hlo i hi
      have ht3 : t ≤ 3 := by have := hT4 t ht; omega
      have hNn : 2 ^ (a + 2) * N ≤ n := Nat.mul_div_le n (2 ^ (a + 2))
      have h4 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
      rw [h4] at hNn
      have hA : 2 ^ a * t ≤ 2 ^ a * 3 := Nat.mul_le_mul_left _ ht3
      have hB : 4 * 2 ^ a * (h + 1) ≤ 4 * 2 ^ a * N := Nat.mul_le_mul_left _ (by omega)
      have e : 2 ^ a * (t + 4 * h) = 2 ^ a * t + 4 * 2 ^ a * h := by ring
      have e2 : 4 * 2 ^ a * (h + 1) = 4 * 2 ^ a * h + 4 * 2 ^ a := by ring
      omega
    have hc := parity_core_D Δ hnL ha1 haL hb₁ hrun hba Tv τ hT4 hτT hττ hflip hnext N hle
    change _ ≤ 2 * (parTargetD n Δ).card at hc
    rw [hT2] at hc
    have hpow : 2 ^ L = 16 * (2 ^ (a - 1) * 2 ^ (L - a - 3)) := by
      rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    have : 2 ^ (a - 1) * 2 ^ (L - a - 3) ≤ 2 ^ (a - 1) * N := Nat.mul_le_mul_left _ hN
    rw [hpow]
    have e : 2 ^ (a - 1) * (2 * N) = 2 * (2 ^ (a - 1) * N) := by ring
    omega
  · have hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < 1, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n := by
      intro i hi t ht h hh
      have h0 : h = 0 := by omega
      subst h0
      have ht4 := hT4 t ht
      obtain ⟨-, -, hc2⟩ := carry_shape (h := 0) ha1 hb₁ hrun hba hi ht4
      rw [hedge h2 t ht, h2] at hc2
      have hlt : (2 * i + 1) + 2 ^ a * (t + 4 * 0) < 2 ^ L := by
        rw [← h2, pow_add]
        have hiA := hlo i hi
        have hA : 2 ^ a * t ≤ 2 ^ a * 3 := Nat.mul_le_mul_left _ (by omega)
        simp only [mul_zero, add_zero]
        omega
      exact (chain_a_le_iff hlt hnL).2 hc2
    have hc := parity_core_D Δ hnL ha1 haL hb₁ hrun hba Tv τ hT4 hτT hττ hflip hnext 1 hle
    change _ ≤ 2 * (parTargetD n Δ).card at hc
    rw [hT2, mul_one] at hc
    have hpow : 2 ^ L ≤ 16 * 2 ^ (a - 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **Lemma `lem:e19-parity`** (D5 §12.1, label `lem:e19-parity`): let `n ≥ 2` have `L` binary
digits, let `Δ ∈ ℤ` and `n ∉ 𝓕_Δ`. Then at least `2^{L-4}` odd `u` with `0 ≤ u ≤ n` have
`s(u) - s(n - u) ≡ Δ (mod 2)` (stated as `2^L ≤ 16 · #{…}`). The proof is that of
`lemma_parity_III` (`lem:parity`, D5 §11.2), with the involution counted in the class of `Δ`. -/
theorem lemma_e19_parity {n : ℕ} {Δ : ℤ} (hn : 2 ≤ n) (hF : ¬ InFDelta Δ n) :
    2 ^ n.size ≤ 16 * ((range (n + 1)).filter
      (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))).card := by
  classical
  change 2 ^ n.size ≤ 16 * (parTargetD n Δ).card
  set L := n.size with hLdef
  have hnL : n < 2 ^ L := Nat.lt_size_self n
  have hL2 : 2 ≤ L := Nat.lt_size.2 (by simpa using hn)
  have htop : bit n (L - 1) = 1 := bit_size_sub_one (by omega)
  have hlow : 2 ^ (L - 1) ≤ n := Nat.lt_size.1 (by omega)
  set b₁ := bit n 0 with hb₁def
  have hb₁ : b₁ ≤ 1 := bit_le_one n 0
  by_cases hex : ∃ j, j < L ∧ bit n j ≠ b₁
  · set a := Nat.find hex with hadef
    have ha := Nat.find_spec hex
    rw [← hadef] at ha
    have hrun : ∀ j < a, bit n j = b₁ := by
      intro j hj
      have := Nat.find_min hex hj
      push Not at this
      exact this (by omega)
    have ha1 : 1 ≤ a := by
      by_contra h
      have : a = 0 := by omega
      rw [this] at ha
      exact ha.2 rfl
    have hba : bit n a = 1 - b₁ := by have := bit_le_one n a; have := ha.2; omega
    rcases (by omega : a + 1 = L ∨ a + 2 ≤ L) with haL | haL
    · -- `n = 2^{L-1}` with `L` even
      have hb0 : b₁ = 0 := by
        have : bit n a = 1 := by rw [show a = L - 1 by omega]; exact htop
        omega
      have hn_eq : n = 2 ^ (L - 1) := by
        have e := mod_two_pow_eq_sum n L
        rw [Nat.mod_eq_of_lt hnL, show L = (L - 1) + 1 by omega, sum_range_succ] at e
        rw [e]
        have : ∑ j ∈ range (L - 1), bit n j * 2 ^ j = 0 :=
          sum_eq_zero (fun j hj => by rw [hrun j (by simp at hj; omega), hb0]; simp)
        rw [this, show bit n (L - 1) = 1 from htop]; simp
      have hLe : Even (((L - 1 - 1 : ℕ) : ℤ) - Δ) := by
        by_contra h
        apply hF; right
        refine ⟨L - 1, by omega, ?_, hn_eq⟩
        rw [Int.not_even_iff_odd] at h
        obtain ⟨r, hr⟩ := h
        exact ⟨r + 1, by omega⟩
      have hc := card_odd_le_D (Δ := Δ) (n := n) (k := L - 1) (by omega) (fun u hu hodd => by
        have hu0 : bit u 0 = 1 := by rw [bit_zero_eq]; exact hodd
        have hun : u ≤ n := by omega
        refine ⟨hun, even_sub_of (even_D_iff hnL hun) ?_⟩
        have hcar := carry_first_run (n := n) (u := u) hb₁ hu0 hrun
        have hset : (range L).filter (fun j => carry n u j ≠ bit n j) = Ico 1 (L - 1) := by
          ext j
          simp only [mem_filter, mem_range, mem_Ico]
          constructor
          · rintro ⟨hjL, hj⟩
            refine ⟨?_, ?_⟩
            · by_contra h0
              have : j = 0 := by omega
              subst this
              apply hj; rw [carry_zero, hrun 0 (by omega), hb0]
            · by_contra hj'
              have : j = L - 1 := by omega
              apply hj; rw [hcar j (by omega) (by omega), this, htop, hb0]
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, ?_⟩
            rw [hcar j h1 (by omega), hrun j (by omega), hb0]; omega
        rw [hset, Nat.card_Ico]
        exact hLe)
      have : 2 ^ L = 4 * 2 ^ (L - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have h' : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [show L - 1 - 1 = L - 2 by omega] at hc
      omega
    · by_cases hm : bit n (a + 1) = 1 - b₁
      · -- `ℓ₂ ≥ 2`: swap the bits `a` and `a + 1`
        apply parity_apply_D Δ hnL hlow ha1 haL hb₁ hrun hba {1, 2} (fun t => 3 - t) (by decide)
        · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rw [hm]; rcases ht with rfl | rfl <;> omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rw [hm]; unfold nextc; rcases ht with rfl | rfl <;> split_ifs <;> omega
        · intro hL t ht
          have hm1 : bit n (a + 1) = 1 := by rw [show a + 1 = L - 1 by omega]; exact htop
          simp only [mem_insert, mem_singleton] at ht
          rw [hm1]; unfold nextc; rcases ht with rfl | rfl <;> simp
      · -- `ℓ₂ = 1`, `r ≥ 3`: change the bit `a`
        have hm' : bit n (a + 1) = b₁ := by have := bit_le_one n (a + 1); omega
        rcases (by omega : b₁ = 0 ∨ b₁ = 1) with h0 | h1
        · apply parity_apply_D Δ hnL hlow ha1 haL hb₁ hrun hba {2, 3} (fun t => 5 - t) (by decide)
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h0]; rcases ht with rfl | rfl <;> omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h0]; unfold nextc; rcases ht with rfl | rfl <;> simp
          · intro hL t ht
            have hm1 : bit n (a + 1) = 1 := by rw [show a + 1 = L - 1 by omega]; exact htop
            omega
        · apply parity_apply_D Δ hnL hlow ha1 haL hb₁ hrun hba {0, 1} (fun t => 1 - t) (by decide)
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; rcases ht with rfl | rfl <;> omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; unfold nextc; rcases ht with rfl | rfl <;> simp
          · intro hL t ht
            simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; unfold nextc; rcases ht with rfl | rfl <;> simp
  · -- one run: `n = 2^L - 1` with `L` even
    push Not at hex
    have hb1 : b₁ = 1 := by rw [← hex (L - 1) (by omega)]; exact htop
    have hones : ∀ j < L, bit n j = 1 := fun j hj => by rw [hex j hj, hb1]
    have hn1 := eq_two_pow_sub_one_of_ones hnL hones
    have hLe : Even ((L : ℤ) - Δ) := by
      by_contra h
      exact hF (Or.inl ⟨L, by omega, h, by omega⟩)
    have hc := card_odd_le_D (Δ := Δ) (n := n) (k := L) (by omega) (fun u hu hodd => by
      have hu0 : bit u 0 = 1 := by rw [bit_zero_eq]; exact hodd
      have hun : u ≤ n := by omega
      refine ⟨hun, even_sub_of (even_D_iff hnL hun) ?_⟩
      have hcar := carry_first_run (n := n) (u := u) (a := L) hb₁ hu0 (fun j hj => hex j hj)
      have hset : (range L).filter (fun j => carry n u j ≠ bit n j) = range L := by
        apply filter_true_of_mem
        intro j hj
        simp only [mem_range] at hj
        rw [hones j hj]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · rw [hcar j hj0 hj.le, hb1]; omega
      rw [hset, card_range]; exact hLe)
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-! ## Lemma `lem:e2c-collars` (collars with free ends) -/

/-- `k` starts a run of the digits of `n` at the positions `A, A+1, …` (the block `M` of
`lem:e2c-collars`): `k = A`, or `k > A` and the digit changes at `k`. -/
def IsRunStartA (n A k : ℕ) : Prop := k = A ∨ (A < k ∧ bit n k ≠ bit n (k - 1))

/-- `j ∈ W = {0, …, A-1} ∪ K₁ ∪ … ∪ K_r ∪ {L-A, …, L-1}` (for `j < L`): `j` is among the `A`
lowest or `A` highest positions, or within the first `T` positions of its run in `M`. -/
def InWplus (n L A T j : ℕ) : Prop :=
  j < A ∨ L - A ≤ j ∨
    ∃ k, IsRunStartA n A k ∧ k ≤ j ∧ j < k + T ∧ ∀ i, k ≤ i → i ≤ j → bit n i = bit n k

/-- `u ∈ 𝒞`: for every run `B_i` of `M = {A, …, L-A-1}` of length `> T`, the bits of `u` on its
collar `K_i` are not all equal to the digit `b_i` of the run. -/
def InCplus (n L A T u : ℕ) : Prop :=
  ∀ k, IsRunStartA n A k → k + T < L - A → (∀ i, k ≤ i → i ≤ k + T → bit n i = bit n k) →
    ∃ i, k ≤ i ∧ i < k + T ∧ bit u i ≠ bit n k

/-- The start (in `M`) of the run containing `j ≥ A`, and the digits from it to `j`. -/
theorem exists_run_startA (n A j : ℕ) (hAj : A ≤ j) :
    ∃ k, IsRunStartA n A k ∧ k ≤ j ∧ ∀ i, k ≤ i → i ≤ j → bit n i = bit n k := by
  classical
  set k := Nat.findGreatest (fun k => IsRunStartA n A k) j with hkdef
  have hk : IsRunStartA n A k := Nat.findGreatest_spec (P := fun k => IsRunStartA n A k)
    hAj (Or.inl rfl)
  have hAk : A ≤ k := Nat.le_findGreatest (P := fun k => IsRunStartA n A k) hAj (Or.inl rfl)
  have hkj : k ≤ j := Nat.findGreatest_le j
  refine ⟨k, hk, hkj, ?_⟩
  intro i hki hij
  induction i, hki using Nat.le_induction with
  | base => rfl
  | succ i hki ih =>
    have hnot : ¬ IsRunStartA n A (i + 1) :=
      Nat.findGreatest_is_greatest (P := fun k => IsRunStartA n A k) (by omega) hij
    unfold IsRunStartA at hnot
    push Not at hnot
    rw [show i + 1 - 1 = i by omega] at hnot
    rw [hnot.2 (by omega), ih (by omega)]

/-- **Lemma `lem:e2c-collars`** (D5 §11.8, label `lem:e2c-collars`): let `n` have `L` digits,
`0 ≤ A`, `T ≥ 0` (the paper: `A < L/2`, `T ≥ 1`; not needed), and `u ∈ 𝒞` (`InCplus`). Then every
position `j < L` outside `W` (`InWplus`) is stuck; and for every `u'` whose bits agree with those
of `u` at the positions of `W` below `L`, the carries `c_0, …, c_L` are those of `u`, so the set
of stuck positions below `L` and the carry `c_L` depend only on the bits of `u` at `W`. -/
theorem lemma_e2c_collars {n L A T u : ℕ} (hC : InCplus n L A T u) :
    (∀ j < L, ¬ InWplus n L A T j → carry n u j ≠ bit n j) ∧
    (∀ u', (∀ j < L, InWplus n L A T j → bit u' j = bit u j) →
      ∀ j ≤ L, carry n u' j = carry n u j) := by
  have part1 : ∀ j < L, ¬ InWplus n L A T j → carry n u j ≠ bit n j := by
    intro j hjL hW
    have hAj : A ≤ j := by by_contra h; exact hW (Or.inl (by omega))
    have hjM : j < L - A := by by_contra h; exact hW (Or.inr (Or.inl (by omega)))
    obtain ⟨k, hk, hkj, hdig⟩ := exists_run_startA n A j hAj
    have hkT : k + T ≤ j := by
      by_contra h
      exact hW (Or.inr (Or.inr ⟨k, hk, hkj, by omega, hdig⟩))
    obtain ⟨i, hi1, hi2, hi3⟩ := hC k hk (by omega) (fun i h1 h2 => hdig i h1 (by omega))
    rw [hdig j hkj le_rfl]
    exact (carry_ne_of_run hkj (fun i h1 h2 => hdig i h1 (by omega))).2
      (Or.inr ⟨i, hi1, by omega, hi3⟩)
  refine ⟨part1, ?_⟩
  intro u' hagree j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    have e1 : carry n u (j + 1) = if carry n u j = bit n j then bit u j else carry n u j := rfl
    have e2 : carry n u' (j + 1) = if carry n u' j = bit n j then bit u' j else carry n u' j := rfl
    rw [e1, e2, ih]
    by_cases hfree : carry n u j = bit n j
    · have hWj : InWplus n L A T j := by
        by_contra hW; exact part1 j (by omega) hW hfree
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfree), ite_eq_left_of_eq_true _ _ (eq_true hfree),
        hagree j (by omega) hWj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfree),
        ite_eq_right_of_eq_false _ _ (eq_false hfree)]

open Classical in
/-- The count before `lem:e2c-collars`: at most `r 2^{L-T}` of the `u < 2^L` lie outside `𝒞`,
where `r` is the number of runs of the digits of `n` at the positions of `M = {A, …, L-A-1}`. -/
theorem card_not_InCplus_le (n L A T : ℕ) :
    ((Finset.range (2 ^ L)).filter (fun u => ¬ InCplus n L A T u)).card ≤
      ((Finset.range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card * 2 ^ (L - T) := by
  set R := (Finset.range L).filter (fun k => IsRunStartA n A k ∧ k + T < L - A)
  have hsub : (Finset.range (2 ^ L)).filter (fun u => ¬ InCplus n L A T u) ⊆
      R.biUnion (fun k => (Finset.range (2 ^ L)).filter
        (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨huL, hC⟩ := hu
    unfold InCplus at hC
    push Not at hC
    obtain ⟨k, hk, hkT, -, hbits⟩ := hC
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, R]
    exact ⟨k, ⟨by omega, hk, hkT⟩, huL, fun i h1 h2 => hbits i h1 h2⟩
  calc ((Finset.range (2 ^ L)).filter (fun u => ¬ InCplus n L A T u)).card
      ≤ (R.biUnion (fun k => (Finset.range (2 ^ L)).filter
          (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k))).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ R, ((Finset.range (2 ^ L)).filter
          (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ R, 2 ^ (L - T) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [R, Finset.mem_filter, Finset.mem_range] at hk
        exact card_prescribed_bits_le (by omega) (fun _ => bit n k)
    _ = R.card * 2 ^ (L - T) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((Finset.range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card * 2 ^ (L - T) := by
        apply Nat.mul_le_mul_right
        apply Finset.card_le_card
        intro k hk
        simp only [R, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1, by omega⟩

/-! ## Towards Theorem `thm:e19-fewruns`: one pattern with an offset -/

/-- **One pattern with an offset** (proof of Theorem `thm:e19-fewruns`, changes (1) and (3)):
the abstract counting step `pattern_count` of Theorem R (`TheoremRPatterns`), applied to
`D - Δ`, with the model value bounded below by Lemma `lem:e19-binom` instead of `model_lower`.
If on `S` the difference `D(u) - Δ` is even with `|D(u) - Δ| < 2M`, and at every `α_k = k/(2M)`,
`k < M`, the sum `Σ_{u ∈ S} w(u) e(α_k (D(u) - Δ))` is within `E` of the model
`M_ϖ e(α_k (ℓ - 2j)) cos(2πα_k)^ℓ` (`ℓ - 2j` playing the role of `κ - Δ`), then
`Σ_{u ∈ S, D(u) = Δ} w(u) ≥ M_ϖ (2ℓ+2)^{-1/2} exp(-d²/(ℓ - |d|)) - E` with `d = 2j - ℓ`,
provided `|d| < ℓ` and `M_ϖ ≥ 0`. -/
theorem pattern_count_offset {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) (hℓ : 1 ≤ ℓ)
    (hd : |(2 * j : ℤ) - ℓ| < ℓ) (S : Finset ℕ) (w : ℕ → ℝ) (D : ℕ → ℤ) (Δ : ℤ)
    (hD : ∀ u ∈ S, Even (D u - Δ) ∧ |D u - Δ| < 2 * M) (Mϖ E : ℝ) (hMϖ : 0 ≤ Mϖ)
    (hE : ∀ k < M, ‖∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * ((D u - Δ : ℤ) : ℝ) / (2 * M)) -
        (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
          (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ)‖ ≤ E) :
    Mϖ * (1 / Real.sqrt (2 * ℓ + 2) *
        Real.exp (-((((2 * j : ℤ) - ℓ : ℤ) : ℝ) ^ 2) / (ℓ - |((((2 * j : ℤ) - ℓ : ℤ)) : ℝ)|))) - E ≤
      ∑ u ∈ S, if D u = Δ then w u else 0 := by
  have h := pattern_count hM hj S w (fun u => D u - Δ) hD Mϖ E hE
  have hsum : (∑ u ∈ S, if D u - Δ = 0 then w u else 0) = ∑ u ∈ S, if D u = Δ then w u else 0 := by
    refine sum_congr rfl fun u _ => ?_
    have : (D u - Δ = 0) ↔ (D u = Δ) := sub_eq_zero
    simp only [this]
  rw [hsum] at h
  have hb := lemma_e19_binom (N := ℓ) (j := j) (d := (2 * j : ℤ) - ℓ) hℓ hd (by ring)
  have : Mϖ * (1 / Real.sqrt (2 * ℓ + 2) *
      Real.exp (-((((2 * j : ℤ) - ℓ : ℤ) : ℝ) ^ 2) / (ℓ - |((((2 * j : ℤ) - ℓ : ℤ)) : ℝ)|))) ≤
      Mϖ * (ℓ.choose j / 2 ^ ℓ) := mul_le_mul_of_nonneg_left hb hMϖ
  linarith

open Classical in
/-- **The good `u` for the offset** (proof of Theorem `thm:e19-fewruns`, change (1): the classes
with `D ≡ Δ (mod 2)` in place of the even ones): the Δ-version of `count_good` (Theorem R), from
`lemma_e19_parity` and (eq:fr-Cc): at least `2^{L-4} - r 2^{L-T}` odd `u ≤ n` in `𝒞` have
`s(u) - s(n - u) ≡ Δ (mod 2)`, for `n ∉ 𝓕_Δ`. -/
theorem count_good_D {n : ℕ} {Δ : ℤ} (hn : 2 ≤ n) (hF : ¬ InFDelta Δ n) (T : ℕ) :
    2 ^ n.size ≤ 16 * (((range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even ((s u : ℤ) - s (n - u) - Δ) ∧ InC n n.size T u)).card +
      ((range n.size).filter (fun k => IsRunStart n k)).card * 2 ^ (n.size - T)) := by
  classical
  have hpar := lemma_e19_parity hn hF
  have hsplit := card_filter_add_card_filter_not (s := (range (n + 1)).filter
    (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))) (fun u => InC n n.size T u)
  have hnL : n < 2 ^ n.size := Nat.lt_size_self n
  have hbad : ((range (n + 1)).filter
      (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))).filter
      (fun u => ¬ InC n n.size T u) ⊆ (range (2 ^ n.size)).filter (fun u => ¬ InC n n.size T u) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2⟩
  have hbadc := (card_le_card hbad).trans (card_not_InC_le n n.size T)
  have hgood : ((range (n + 1)).filter
      (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u) - Δ))).filter
      (fun u => InC n n.size T u) = (range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even ((s u : ℤ) - s (n - u) - Δ) ∧ InC n n.size T u) := by
    rw [filter_filter]; congr 1; ext u; tauto
  rw [hgood] at hsplit
  omega

end DigitSums

#print axioms DigitSums.prop_e19_obstruction
#print axioms DigitSums.obstruction_log_sum
#print axioms DigitSums.lemma_e19_binom
#print axioms DigitSums.lemma_e19_stuck
#print axioms DigitSums.lemma_e19_parity
#print axioms DigitSums.lemma_e2c_collars
#print axioms DigitSums.card_not_InCplus_le
#print axioms DigitSums.pattern_count_offset
#print axioms DigitSums.count_good_D
