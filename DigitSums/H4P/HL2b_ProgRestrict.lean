import Mathlib

/-!
# HL2b_ProgRestrict — blueprint node L4.4b (zero-loss progression restriction)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of
`lem:w-uniform-peluse`, Step 4, lines 478–488. The displayed inequality (lines 481–484): for a
`1`-bounded `g`,
`|E_{x∈[M_t]} g(x)|² = |E_{v mod q'} E_{x'∈[M_t/q']} g(q'x'+v)|² + O(q'/M_t)
                     ≤ E_{v mod q'} |E_{x'∈[M_t/q']} g(q'x'+v)|² + O(q'/M_t)`,
and "iterating over all `s-2` unconstrained directions" (lines 485–488).

Lean form (READING CHOICES). The interval is `[a, a+M)` for an arbitrary integer start `a`
(the paper's `[M_t] = {1, …, M_t}` is `a = 1`); `[M_t/q']` is read as `x' ∈ {0, …, ⌊M/q⌋ - 1}`
and the progression `q'x' + v` is anchored at the interval's start, `x = a + q x' + v`
(`0 ≤ v < q`); a different anchoring moves at most `q` points and changes only the `O(q/M)`
term. The `O(q'/M_t)` is made explicit: `4q/M`.

PROVED (complete proofs, no axioms beyond the standard three):
* `sum_range_mul_eq` : `∑_{x<qK} f x = ∑_{v<q} ∑_{x'<K} f(qx'+v)` (the progression split).
* `avg_sub_avgRestrict_le` : `|E_{[a,a+M)} g - E_{[a,a+qK)} g| ≤ 2q/M`, `K = ⌊M/q⌋` (the "`=` …
  `+ O(q'/M_t)`" step).
* `prog_restrict` : **the displayed inequality**,
  `‖E_{x∈[a,a+M)} g x‖² ≤ (1/q) ∑_{v<q} ‖E_{x'<⌊M/q⌋} g(a + qx' + v)‖² + 4q/M`
  for `‖g‖ ≤ 1`, `q ≥ 1`, `M ≥ 1`.
* `prog_restrict_avg` : the same averaged over any finite family of further variables (the
  form in which it is applied "one direction at a time"):
  `E_{i∈s} ‖E_{x} G i x‖² ≤ E_{i∈s} (1/q) ∑_{v<q} ‖E_{x'} G i (a + qx' + v)‖² + 4q/M`.

NARROWER than the paper: the iterated statement for the mixed box norm
`‖f‖_{□(M_t,…,M_t,q'[M_t/q'])}^{2^{s-1}} ≤ E_{v mod q'} ‖f(q'·+v)‖_{U^{s-1}[M_t/q']}^{2^{s-1}}
+ O(q'/M_t)` (line 487) is not formalized: the paper does not define the mixed box norm
`‖·‖_{□(…)}` or `U^{s-1}[M_t/q']` (normalisation, ranges of the differencing variables, and how
the restriction of all `s-2` directions to the *same* residue `v` arises from restricting each
direction separately). See the findings in `HL2b_STATUS.md`. `prog_restrict_avg` is the
one-direction step that the iteration applies.
-/

open Finset

namespace H4P.HL2b

/-- `∑_{x<qK} f x = ∑_{v<q} ∑_{x'<K} f(q x' + v)`. -/
theorem sum_range_mul_eq {β : Type*} [AddCommMonoid β] (f : ℕ → β) (q K : ℕ) :
    ∑ x ∈ range (q * K), f x = ∑ v ∈ range q, ∑ x' ∈ range K, f (q * x' + v) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

/-- `|E_{[a,a+M)} g - E_{[a,a+qK)} g| ≤ 2q/M` with `K = ⌊M/q⌋`, for `‖g‖ ≤ 1`. -/
theorem avg_sub_avgRestrict_le (g : ℕ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (a M q : ℕ) (hq : 1 ≤ q)
    (hM : 1 ≤ M) :
    ‖(1 / (M : ℂ)) * ∑ x ∈ range M, g (a + x)
        - (1 / ((q * (M / q) : ℕ) : ℂ)) * ∑ x ∈ range (q * (M / q)), g (a + x)‖
      ≤ 2 * (q : ℝ) / M := by
  set N := q * (M / q) with hN
  have hNM : N ≤ M := Nat.mul_div_le M q
  have hMN : M - N < q := by
    have := Nat.mod_lt M (show q > 0 by omega)
    have := Nat.div_add_mod M q
    omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S1 := ∑ x ∈ range N, g (a + x)
  set S2 := ∑ x ∈ range (M - N), g (a + (N + x))
  have hsplit : ∑ x ∈ range M, g (a + x) = S1 + S2 := by
    have : M = N + (M - N) := by omega
    conv_lhs => rw [this]
    rw [sum_range_add]
  have hS1 : ‖S1‖ ≤ N := by
    calc ‖S1‖ ≤ ∑ x ∈ range N, ‖g (a + x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range N, (1 : ℝ) := sum_le_sum fun x _ => hg _
      _ = N := by simp
  have hS2 : ‖S2‖ ≤ (M - N : ℕ) := by
    calc ‖S2‖ ≤ ∑ x ∈ range (M - N), ‖g (a + (N + x))‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range (M - N), (1 : ℝ) := sum_le_sum fun x _ => hg _
      _ = (M - N : ℕ) := by simp
  rw [hsplit]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- `N = 0`: then `M < q`
    rw [hN0] at hS1 hMN ⊢
    simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero]
    have hS1' : ‖S1‖ ≤ 0 := by simpa using hS1
    calc ‖1 / (M : ℂ) * (S1 + S2)‖ = (1 / (M : ℝ)) * ‖S1 + S2‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ (1 / (M : ℝ)) * (‖S1‖ + ‖S2‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (1 / (M : ℝ)) * (0 + (M - 0 : ℕ)) := by rw [hN0] at hS2; gcongr
      _ = 1 := by simp only [Nat.sub_zero, zero_add]; field_simp
      _ ≤ 2 * (q : ℝ) / M := by
          rw [le_div_iff₀ hMr]
          have : (M : ℝ) < q := by exact_mod_cast (show M < q by omega)
          linarith
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hkey : 1 / (M : ℂ) * (S1 + S2) - 1 / (N : ℂ) * S1
        = ((1 / (M : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) * S1 + ((1 / (M : ℝ) : ℝ) : ℂ) * S2 := by
      push_cast; ring
    rw [hkey]
    have hc1 : |1 / (M : ℝ) - 1 / (N : ℝ)| = 1 / N - 1 / M := by
      rw [abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hNr (by exact_mod_cast hNM)
    calc ‖((1 / (M : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) * S1 + ((1 / (M : ℝ) : ℝ) : ℂ) * S2‖
        ≤ ‖((1 / (M : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) * S1‖ + ‖((1 / (M : ℝ) : ℝ) : ℂ) * S2‖ :=
          norm_add_le _ _
      _ = (1 / N - 1 / M) * ‖S1‖ + (1 / M) * ‖S2‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, hc1, abs_of_pos (by positivity)]
      _ ≤ (1 / N - 1 / M) * N + (1 / M) * (M - N : ℕ) := by
          gcongr
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hNr (by exact_mod_cast hNM)
      _ = 2 * ((M - N : ℕ) : ℝ) / M := by
          push_cast [hNM]
          field_simp
          ring
      _ ≤ 2 * (q : ℝ) / M := by
          gcongr

/-- **L4.4b, the displayed inequality (lines 481–484).** For `‖g‖ ≤ 1`, `q ≥ 1`, `M ≥ 1`,
`K = ⌊M/q⌋`:
`‖E_{x∈[a,a+M)} g x‖² ≤ (1/q) ∑_{v<q} ‖E_{x'<K} g(a + q x' + v)‖² + 4q/M`. -/
theorem prog_restrict (g : ℕ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (a M q : ℕ) (hq : 1 ≤ q) (hM : 1 ≤ M) :
    ‖(1 / (M : ℂ)) * ∑ x ∈ range M, g (a + x)‖ ^ 2
      ≤ (1 / (q : ℝ)) * ∑ v ∈ range q,
          ‖(1 / ((M / q : ℕ) : ℂ)) * ∑ x' ∈ range (M / q), g (a + (q * x' + v))‖ ^ 2
        + 4 * (q : ℝ) / M := by
  set K := M / q with hK
  set A := (1 / (M : ℂ)) * ∑ x ∈ range M, g (a + x)
  set B := (1 / ((q * K : ℕ) : ℂ)) * ∑ x ∈ range (q * K), g (a + x)
  set c : ℕ → ℂ := fun v => (1 / (K : ℂ)) * ∑ x' ∈ range K, g (a + (q * x' + v))
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hAle : ‖A‖ ≤ 1 := by
    calc ‖A‖ = (1 / (M : ℝ)) * ‖∑ x ∈ range M, g (a + x)‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ (1 / (M : ℝ)) * ∑ _x ∈ range M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => hg _))
            (by positivity)
      _ = 1 := by simp; field_simp
  -- `B` is the average of the `c v`
  have hBc : B = (1 / (q : ℂ)) * ∑ v ∈ range q, c v := by
    simp only [B, c]
    rw [sum_range_mul_eq (fun x => g (a + x)) q K, ← mul_sum]
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · rw [hK0]; simp
    · push_cast
      field_simp
  have hcle : ∀ v, ‖c v‖ ≤ 1 := by
    intro v
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · simp [c, hK0]
    · have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
      calc ‖c v‖ = (1 / (K : ℝ)) * ‖∑ x' ∈ range K, g (a + (q * x' + v))‖ := by
            simp only [c]; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        _ ≤ (1 / (K : ℝ)) * ∑ _x ∈ range K, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => hg _))
              (by positivity)
        _ = 1 := by simp; field_simp
  have hBle : ‖B‖ ≤ 1 := by
    rw [hBc]
    calc ‖(1 / (q : ℂ)) * ∑ v ∈ range q, c v‖
        = (1 / (q : ℝ)) * ‖∑ v ∈ range q, c v‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ (1 / (q : ℝ)) * ∑ _v ∈ range q, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun v _ => hcle v))
            (by positivity)
      _ = 1 := by simp; field_simp
  -- Jensen in `v`
  have hJ : ‖B‖ ^ 2 ≤ (1 / (q : ℝ)) * ∑ v ∈ range q, ‖c v‖ ^ 2 := by
    rw [hBc]
    have h1 : ‖(1 / (q : ℂ)) * ∑ v ∈ range q, c v‖ ≤ (1 / (q : ℝ)) * ∑ v ∈ range q, ‖c v‖ := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h2 : (∑ v ∈ range q, ‖c v‖) ^ 2 ≤ q * ∑ v ∈ range q, ‖c v‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := range q) (f := fun v => ‖c v‖)
      simpa using this
    calc ‖(1 / (q : ℂ)) * ∑ v ∈ range q, c v‖ ^ 2
        ≤ ((1 / (q : ℝ)) * ∑ v ∈ range q, ‖c v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 / (q : ℝ)) ^ 2 * (∑ v ∈ range q, ‖c v‖) ^ 2 := by ring
      _ ≤ (1 / (q : ℝ)) ^ 2 * (q * ∑ v ∈ range q, ‖c v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / (q : ℝ)) * ∑ v ∈ range q, ‖c v‖ ^ 2 := by field_simp
  -- comparison of `A` and `B`
  have hAB : ‖A - B‖ ≤ 2 * (q : ℝ) / M := avg_sub_avgRestrict_le g hg a M q hq hM
  have hsq : ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 + 4 * (q : ℝ) / M := by
    have htri : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      have := norm_add_le B (A - B); simpa using this
    have hB0 := norm_nonneg B
    have hA0 := norm_nonneg A
    by_cases hle : ‖A‖ ≤ ‖B‖
    · have : ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 := pow_le_pow_left₀ hA0 hle 2
      have : (0 : ℝ) ≤ 4 * q / M := by positivity
      linarith
    · push Not at hle
      have : ‖A‖ ^ 2 - ‖B‖ ^ 2 = (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by ring
      have h1 : ‖A‖ - ‖B‖ ≤ 2 * (q : ℝ) / M := by linarith
      have h2 : ‖A‖ + ‖B‖ ≤ 2 := by linarith
      have h3 : (0 : ℝ) ≤ ‖A‖ - ‖B‖ := by linarith
      have : (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) ≤ (2 * (q : ℝ) / M) * 2 :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
      have : (2 * (q : ℝ) / M) * 2 = 4 * q / M := by ring
      linarith
  calc ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 + 4 * (q : ℝ) / M := hsq
    _ ≤ (1 / (q : ℝ)) * ∑ v ∈ range q, ‖c v‖ ^ 2 + 4 * (q : ℝ) / M := by linarith

/-- **L4.4b, one direction inside an average over the other variables** (the step iterated at
lines 485–488). For a finite nonempty family `s` and `‖G i x‖ ≤ 1`:
`E_{i∈s} ‖E_{x∈[a,a+M)} G i x‖² ≤ E_{i∈s} (1/q) ∑_{v<q} ‖E_{x'<⌊M/q⌋} G i (a+qx'+v)‖² + 4q/M`. -/
theorem prog_restrict_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (G : ι → ℕ → ℂ)
    (hG : ∀ i x, ‖G i x‖ ≤ 1) (a M q : ℕ) (hq : 1 ≤ q) (hM : 1 ≤ M) :
    (1 / (s.card : ℝ)) * ∑ i ∈ s, ‖(1 / (M : ℂ)) * ∑ x ∈ range M, G i (a + x)‖ ^ 2
      ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (1 / (q : ℝ)) * ∑ v ∈ range q,
          ‖(1 / ((M / q : ℕ) : ℂ)) * ∑ x' ∈ range (M / q), G i (a + (q * x' + v))‖ ^ 2
        + 4 * (q : ℝ) / M := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum := sum_le_sum fun i (_ : i ∈ s) => prog_restrict (G i) (hG i) a M q hq hM
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  calc (1 / (s.card : ℝ)) * ∑ i ∈ s, ‖(1 / (M : ℂ)) * ∑ x ∈ range M, G i (a + x)‖ ^ 2
      ≤ (1 / (s.card : ℝ)) * (∑ i ∈ s, (1 / (q : ℝ)) * ∑ v ∈ range q,
          ‖(1 / ((M / q : ℕ) : ℂ)) * ∑ x' ∈ range (M / q), G i (a + (q * x' + v))‖ ^ 2
          + s.card * (4 * (q : ℝ) / M)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

end H4P.HL2b

#print axioms H4P.HL2b.sum_range_mul_eq
#print axioms H4P.HL2b.avg_sub_avgRestrict_le
#print axioms H4P.HL2b.prog_restrict
#print axioms H4P.HL2b.prog_restrict_avg
