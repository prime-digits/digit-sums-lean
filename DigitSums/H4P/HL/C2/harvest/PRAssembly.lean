import Mathlib

/-!
# H4 PR Arithmetic Assembly & Prime Gelfond Equidistribution for All Bases `b ≥ 2` (Q8725)

Machine-checked Lean 4 formalization closing the PR arithmetic assembly and prime Gelfond
gap for every base `b ≥ 2` and every polynomial `P : ℤ[X]` with `2 ≤ P.natDegree` and
`0 < P.leadingCoeff`:

1. `vaughan_identity`: Exact Vaughan's identity for the von Mangoldt function `Λ(n)` (`n > V`),
   proved directly from finite divisor sums (`vonMangoldt_sum` and `moebius_mul_zeta`).
2. `typeI_single_shell_bound` & `typeII_cauchy_schwarz_single_shell`: Shift-free single-shell
   reduction of Type I and Type II (bilinear) sums on ordinary dyadic boxes `[M, 2M) × [L, 2L)`
   directly into ONE extended radix shell `[b^(ν - 1), 2 b^ν)` (`ν = Nat.log b L + 1`,
   `b^ν ≤ b * L`) with ZERO polynomial shifts `r ≠ 0`.
3. `chebyshev_pi_lower_bound`: Elementary proof (zero PNT) that `π(N) ≥ N / (4 * log N)` for
   all `N ≥ 16`, via `C(2m, m) ≥ 4^m / (2m + 1)` and `p^{v_p(C(2m, m))} ≤ 2m`.
4. `vonMangoldt_strip_prime_powers` & `abel_remove_log_dyadic`: Exact prime-power stripping
   (`≤ √N log N`) and exact telescoping Abel summation (`≤ B / log M`).
5. `gelfond_primes_all_bases`: Complete prime half of `H4.Spec.gelfond` for EVERY base `b ≥ 2`
   and EVERY `2 ≤ P.natDegree`, deduced unconditionally from `H4.Spec.primes` (`Weight.vonMangoldt`)
   with zero sorries and standard axioms only.
-/

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace H4P.HL.C2.harvest.PRAssembly

/-- Base-`b` digit sum of an integer (identical to `H4.Spec.sb`). -/
def sb (b : ℕ) (n : ℤ) : ℕ := (Nat.digits b n.toNat).sum

/-- `e(t) = exp(2πit)` (identical to `H4.Spec.e`). -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Frozen `H4.Spec.primes` statement for `Weight.vonMangoldt` (`2 ≤ P.natDegree`, all `b ≥ 2`). -/
def PrimesSpecVonMangoldt : Prop :=
  ∀ (b : ℕ) (_hb : 2 ≤ b) (P : ℤ[X]) (_hd : 2 ≤ P.natDegree)
    (_hlead : 0 < P.leadingCoeff) (γ : ℝ) (_hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)

/-! ### 1. Exact Vaughan's Identity for `Λ(n)` -/

/-- Exact Vaughan's identity for the von Mangoldt function: for every `1 ≤ U` and `V < n`,
`Λ(n) = ∑_{d|n, d≤U} μ(d) log(n/d) - ∑_{d|n, d≤U} μ(d) ∑_{e|(n/d), e≤V} Λ(e)
        - ∑_{m|n, U<m, V<n/m} (∑_{d|m, d≤U} μ(d)) Λ(n/m)`. -/
theorem vaughan_identity (n U V : ℕ) (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e)
      - (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m)) := by
  have hn0 : n ≠ 0 := by omega
  -- Step 1: Term 1 - Term 2 = ∑_{d|n, d≤U} μ(d) ∑_{k|(n/d), V<k} Λ(k)
  have h12 :
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e) =
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
        ∑ k ∈ (n / d).divisors.filter (V < ·), Λ k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← mul_sub]
    congr 1
    have hlog : Real.log ((n / d : ℕ) : ℝ) = ∑ k ∈ (n / d).divisors, Λ k :=
      (ArithmeticFunction.vonMangoldt_sum).symm
    rw [hlog]
    have hpart := Finset.sum_filter_add_sum_filter_not (n / d).divisors (· ≤ V) (fun k => Λ k)
    have hnot : (n / d).divisors.filter (fun k => ¬ k ≤ V) =
        (n / d).divisors.filter (V < ·) := by
      ext k; simp only [mem_filter, not_le]
    rw [hnot] at hpart
    linarith
  -- Step 2: Swap sums over (d, k) with d*k | n, d ≤ U, V < k, reindexing by m = n / k
  have hswap :
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
        ∑ k ∈ (n / d).divisors.filter (V < ·), Λ k =
      ∑ m ∈ n.divisors.filter (fun m => V < n / m),
        (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ => (⟨n / p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.2, n / q.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, hdU⟩, ⟨⟨hk_dvd, hnd0⟩, hkV⟩⟩
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd; exact hn0 hd_dvd
      have hdk_dvd : d * k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd
        refine ⟨q, ?_⟩
        have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        calc n = d * (n / d) := h1.symm
          _ = d * (k * q) := by rw [hq]
          _ = d * k * q := by ring
      have hk_dvd_n : k ∣ n := dvd_trans (dvd_mul_left k d) hdk_dvd
      have hk0 : k ≠ 0 := by omega
      have hnk_dvd : n / k ∣ n := Nat.div_dvd_of_dvd hk_dvd_n
      have hnnk : n / (n / k) = k := Nat.div_div_self hk_dvd_n hn0
      have hd_dvd_nk : d ∣ n / k := by
        obtain ⟨q, hq⟩ := hdk_dvd
        refine ⟨q, ?_⟩
        have h1 : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd_n
        have h2 : k * (n / k) = k * (d * q) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h2
      have hnk0 : n / k ≠ 0 := by
        intro h0
        have : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd_n
        rw [h0, mul_zero] at this
        exact hn0 this.symm
      exact ⟨⟨⟨hnk_dvd, hn0⟩, by rwa [hnnk]⟩, ⟨⟨hd_dvd_nk, hnk0⟩, hdU⟩⟩
    · intro q hq
      rcases q with ⟨m, d⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨⟨hm_dvd, _⟩, hnmV⟩, ⟨⟨hd_dvd_m, hm0⟩, hdU⟩⟩
      have hd_dvd_n : d ∣ n := dvd_trans hd_dvd_m hm_dvd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd_m; exact hm0 hd_dvd_m
      have hnd0 : n / d ≠ 0 := by
        intro h0
        have : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
        rw [h0, mul_zero] at this
        exact hn0 this.symm
      have hnm_dvd : n / m ∣ n / d := by
        obtain ⟨q, hq⟩ := hd_dvd_m
        refine ⟨q, ?_⟩
        have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
        have h2 : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
        have h3 : d * (n / d) = d * ((n / m) * q) := by
          calc d * (n / d) = n := h1
            _ = m * (n / m) := h2.symm
            _ = (d * q) * (n / m) := by rw [hq]
            _ = d * ((n / m) * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h3
      exact ⟨⟨⟨hd_dvd_n, hn0⟩, hdU⟩, ⟨⟨hnm_dvd, hnd0⟩, hnmV⟩⟩
    · intro p hp
      rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, _⟩, ⟨⟨hk_dvd, _⟩, _⟩⟩
      have hk_dvd_n : k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd
        refine ⟨d * q, ?_⟩
        have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        calc n = d * (n / d) := h1.symm
          _ = d * (k * q) := by rw [hq]
          _ = k * (d * q) := by ring
      ext
      · rfl
      · exact heq_of_eq (Nat.div_div_self hk_dvd_n hn0)
    · intro q hq
      rcases q with ⟨m, d⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨⟨hm_dvd, _⟩, _⟩, _⟩
      ext
      · exact Nat.div_div_self hm_dvd hn0
      · rfl
    · intro p hp
      rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, _⟩, ⟨⟨hk_dvd, _⟩, _⟩⟩
      have hk_dvd_n : k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd
        refine ⟨d * q, ?_⟩
        have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        calc n = d * (n / d) := h1.symm
          _ = d * (k * q) := by rw [hq]
          _ = k * (d * q) := by ring
      simp [Nat.div_div_self hk_dvd_n hn0]
  -- Step 3: Split m into m ≤ U (only m = 1 survives, giving Λ n) and m > U (Term 3)
  rw [h12, hswap]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (n.divisors.filter (fun m => V < n / m)) (· ≤ U)
    (fun m => (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m))
  have hlow :
      ∑ m ∈ (n.divisors.filter (fun m => V < n / m)).filter (· ≤ U),
        (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) = Λ n := by
    have h1mem : 1 ∈ (n.divisors.filter (fun m => V < n / m)).filter (· ≤ U) := by
      simp [Nat.mem_divisors, hn0, hn, hU]
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1val : (∑ d ∈ (1 : ℕ).divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / 1) = Λ n := by
      have hfilt : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
        ext d; simp only [Nat.divisors_one, mem_filter, mem_singleton]
        constructor
        · intro h; exact h.1
        · intro h; subst h; exact ⟨rfl, hU⟩
      rw [hfilt, sum_singleton, Nat.div_one]
      simp
    have hrest :
        ∑ m ∈ ((n.divisors.filter (fun m => V < n / m)).filter (· ≤ U)).erase 1,
          (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [mem_erase, mem_filter, Nat.mem_divisors] at hm
      rcases hm with ⟨hm1, ⟨⟨hm_dvd, _⟩, _⟩, hmU⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm_dvd; exact hn0 hm_dvd
      have hfilt : m.divisors.filter (· ≤ U) = m.divisors := by
        ext d; simp only [mem_filter, and_iff_left_iff_imp]
        intro hd
        exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hmU
      rw [hfilt]
      have hmob : (∑ d ∈ m.divisors, (μ d : ℤ)) = 0 := by
        have h : (moebius * (zeta : ArithmeticFunction ℤ)) m = ∑ d ∈ m.divisors, (μ d : ℤ) :=
          ArithmeticFunction.coe_mul_zeta_apply
        rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
        have h1 : (1 : ArithmeticFunction ℤ) m = 0 := by simp [hm1]
        linarith
      have hmob_r : (∑ d ∈ m.divisors, (μ d : ℝ)) = 0 := by
        exact_mod_cast hmob
      rw [hmob_r, zero_mul]
    rw [h1val, hrest, add_zero]
  have hhigh :
      ((n.divisors.filter (fun m => V < n / m)).filter (fun m => ¬ m ≤ U)) =
      n.divisors.filter (fun m => U < m ∧ V < n / m) := by
    ext m; simp only [mem_filter, not_le]; tauto
  rw [hlow, hhigh] at hsplit
  linarith

/-! ### 2. Shift-Free Single-Shell Type I & Type II (Cauchy-Schwarz) Reductions -/

/-- Single-shell covering of `[L, 2L)` by `[b^(ν - 1), 2 b^ν)` with `ν = Nat.log b L + 1`
and `b^ν ≤ b * L`. -/
lemma single_shell_cover (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) :
    let ν := Nat.log b L + 1
    b ^ (ν - 1) ≤ L ∧ L < b ^ ν ∧ 2 * L ≤ 2 * b ^ ν ∧ b ^ ν ≤ b * L := by
  intro ν
  have h1 : b ^ (ν - 1) ≤ L := by
    simpa [ν] using Nat.pow_log_le_self b (by omega : L ≠ 0)
  have h2 : L < b ^ ν := Nat.lt_pow_succ_log_self hb L
  have h3 : 2 * L ≤ 2 * b ^ ν := by omega
  have h4 : b ^ ν ≤ b * L := by
    have : b ^ ν = b * b ^ (ν - 1) := by
      simp only [ν, Nat.add_sub_cancel, pow_succ, Nat.mul_comm]
    rw [this]
    exact Nat.mul_le_mul_left b h1
  exact ⟨h1, h2, h3, h4⟩

lemma ceil_div_le_iff' {m a n : ℕ} (hm : 1 ≤ m) :
    (a + m - 1) / m ≤ n ↔ a ≤ m * n := by
  have hm0 : 0 < m := hm
  constructor
  · intro h
    have h1 : a + m - 1 < m * (n + 1) := by
      have := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le h) hm0
      rwa [Nat.mul_comm] at this
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  · intro h
    rw [Nat.div_le_iff_le_mul_add_pred hm0]
    have h1 : n * m = m * n := Nat.mul_comm n m
    omega

lemma lt_ceil_div_iff' {m a' n : ℕ} (hm : 1 ≤ m) :
    n < (a' + m - 1) / m ↔ m * n < a' := by
  have hm0 : 0 < m := hm
  constructor
  · intro h
    have h1 : m * (n + 1) ≤ a' + m - 1 := by
      have := Nat.mul_le_of_le_div m (n + 1) (a' + m - 1) (Nat.succ_le_of_lt h)
      rwa [Nat.mul_comm] at this
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  · intro h
    rw [Nat.lt_div_iff_mul_lt hm0]
    have h1 : n * m = m * n := Nat.mul_comm n m
    omega

lemma filter_mul_Ico_eq_Ico (L m a a' : ℕ) (hm : 1 ≤ m) :
    (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a') =
      Ico (max L ((a + m - 1) / m)) (min (2 * L) ((a' + m - 1) / m)) := by
  ext n
  simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff, ceil_div_le_iff' hm, lt_ceil_div_iff' hm]
  tauto

/-- **Shift-Free Single-Shell Type I Bound**:
For ANY base `b ≥ 2`, ANY dyadic box `[M, 2M) × [L, 2L)`, and ANY `[a, a')`, every inner
`n`-interval lies in ONE extended radix shell `[b^(ν - 1), 2 b^ν)` (`ν = Nat.log b L + 1`)
with ZERO polynomial shift (`F(m * n)` stays homogeneous!). -/
theorem typeI_single_shell_bound (b M L a a' : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (α F : ℕ → ℂ) (B₁ : ℝ) (_hB₁ : 0 ≤ B₁)
    (hShell : ∀ m ∈ Ico M (2 * M),
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ‖∑ n ∈ Ico u v, F (m * n)‖ ≤ B₁) :
    ‖∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), F (m * n)‖
      ≤ (∑ m ∈ Ico M (2 * M), ‖α m‖) * B₁ := by
  obtain ⟨hlo, _, hhi, _⟩ := single_shell_cover b L hb hL
  rw [Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro m hm
  have hm1 : 1 ≤ m := le_trans hM (mem_Ico.mp hm).1
  rw [norm_mul, filter_mul_Ico_eq_Ico L m a a' hm1]
  have hu : b ^ (Nat.log b L) ≤ max L ((a + m - 1) / m) :=
    le_trans (by simpa using hlo) (le_max_left _ _)
  have hv : min (2 * L) ((a' + m - 1) / m) ≤ 2 * b ^ (Nat.log b L + 1) :=
    le_trans (min_le_left _ _) hhi
  exact mul_le_mul_of_nonneg_left (hShell m hm _ _ hu hv) (norm_nonneg _)

/-- **Shift-Free Single-Shell Type II (Cauchy-Schwarz) Bound**:
For ANY base `b ≥ 2`, ANY dyadic box `[M, 2M) × [L, 2L)`, and ANY `[a, a')`, Cauchy-Schwarz
in `n` reduces the bilinear sum to a diagonal term plus off-diagonal pair sums `F(m₁ n) conj(F(m₂ n))`
whose inner intervals `I(m₁, m₂)` ALL lie in ONE extended radix shell `[b^(ν - 1), 2 b^ν)`
(`ν = Nat.log b L + 1`, `b^ν ≤ b * L`) with ZERO polynomial shifts! -/
theorem typeII_cauchy_schwarz_single_shell (b M L a a' : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (α β F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (B₂ : ℝ) (hB₂ : 0 ≤ B₂)
    (hPair : ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M), m₁ ≠ m₂ →
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ‖∑ n ∈ Ico u v, F (m₁ * n) * starRingEnd ℂ (F (m₂ * n))‖ ≤ B₂) :
    ‖∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n)‖ ^ 2
      ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
        ((L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2) := by
  obtain ⟨hlo, _, hhi, _⟩ := single_shell_cover b L hb hL
  let ind : ℕ → ℕ → ℂ := fun m n => if a ≤ m * n ∧ m * n < a' then F (m * n) else 0
  -- Rewrite the bilinear sum with n on the outside
  have hrewrite :
      ∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n) =
      ∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n) := by
    have h1 : ∀ m ∈ Ico M (2 * M),
        α m * ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n) =
        ∑ n ∈ Ico L (2 * L), β n * (α m * ind m n) := by
      intro m _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : a ≤ m * n ∧ m * n < a'
      · simp [ind, h]; ring
      · simp [ind, h]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
  rw [hrewrite]
  -- Apply Cauchy-Schwarz in n ∈ Ico L (2 * L)
  have hcs :
      ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ^ 2 ≤
      (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
        (∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2) := by
    have hnorm : ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ≤
        ∑ n ∈ Ico L (2 * L), ‖β n‖ * ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
    calc ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ^ 2
        ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ * ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
            (∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- Expand ‖∑_m α_m ind(m,n)‖^2 = Re (∑_{m1, m2} α_{m1} conj(α_{m2}) ∑_n ind(m1,n) conj(ind(m2,n)))
  have hexpand :
      ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 ≤
        (L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2 := by
    have hreal :
        ((∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          (α m₁ * starRingEnd ℂ (α m₂)) *
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n) := by
      push_cast
      have hterm : ∀ n ∈ Ico L (2 * L),
          ((‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ : ℝ) : ℂ) ^ 2 =
          ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            (α m₁ * starRingEnd ℂ (α m₂)) * (ind m₁ n * starRingEnd ℂ (ind m₂ n)) := by
        intro n _
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m₂ _
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m₂ _
      rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnorm_eq : ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 =
        ‖((∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hreal]
    have htri :
        ‖∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          (α m₁ * starRingEnd ℂ (α m₂)) *
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ ≤
        ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₁ _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₂ _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
    refine le_trans htri ?_
    have hbound_each : ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M),
        ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ ≤
        (if m₁ = m₂ then (L : ℝ) * ‖α m₁‖ ^ 2 else 0) + B₂ * (‖α m₁‖ * ‖α m₂‖) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases heq : m₁ = m₂
      · subst heq
        simp only [↓reduceIte]
        have hdiag : ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖ ≤ (L : ℝ) := by
          calc ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖
              ≤ ∑ n ∈ Ico L (2 * L), ‖ind m₁ n * starRingEnd ℂ (ind m₁ n)‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Ico L (2 * L), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro n _
                rw [norm_mul, Complex.norm_conj]
                by_cases h : a ≤ m₁ * n ∧ m₁ * n < a'
                · simp [ind, h]
                  have := hF (m₁ * n)
                  nlinarith [norm_nonneg (F (m₁ * n))]
                · simp [ind, h]
            _ = (L : ℝ) := by
                simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
                have : 2 * L - L = L := by omega
                rw [this]
        have h1 : ‖α m₁‖ * ‖α m₁‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖
            ≤ (L : ℝ) * ‖α m₁‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdiag (mul_nonneg (norm_nonneg (α m₁)) (norm_nonneg (α m₁)))
          rw [sq]; linarith
        have h2 : 0 ≤ B₂ * (‖α m₁‖ * ‖α m₁‖) := by positivity
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hm1_1 : 1 ≤ m₁ := le_trans hM (mem_Ico.mp hm₁).1
        have hm2_1 : 1 ≤ m₂ := le_trans hM (mem_Ico.mp hm₂).1
        -- The inner sum is over the single interval I(m₁, m₂) ⊆ [L, 2L) ⊆ [b^(ν-1), 2 b^ν)
        let u := max (max L ((a + m₁ - 1) / m₁)) ((a + m₂ - 1) / m₂)
        let v := min (min (2 * L) ((a' + m₁ - 1) / m₁)) ((a' + m₂ - 1) / m₂)
        have hinner :
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n) =
            ∑ n ∈ Ico u v, F (m₁ * n) * starRingEnd ℂ (F (m₂ * n)) := by
          have hfilt :
              (Ico L (2 * L)).filter (fun n => (a ≤ m₁ * n ∧ m₁ * n < a') ∧ (a ≤ m₂ * n ∧ m₂ * n < a')) =
              Ico u v := by
            ext n
            simp only [mem_filter, mem_Ico, u, v, max_le_iff, lt_min_iff,
              ceil_div_le_iff' hm1_1, lt_ceil_div_iff' hm1_1,
              ceil_div_le_iff' hm2_1, lt_ceil_div_iff' hm2_1]
            tauto
          rw [← hfilt, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          by_cases h1 : a ≤ m₁ * n ∧ m₁ * n < a' <;> by_cases h2 : a ≤ m₂ * n ∧ m₂ * n < a' <;>
            simp [ind, h1, h2]
        rw [hinner]
        have hu : b ^ (Nat.log b L) ≤ u :=
          le_trans (by simpa using hlo) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hv : v ≤ 2 * b ^ (Nat.log b L + 1) :=
          le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hhi
        have hp := hPair m₁ hm₁ m₂ hm₂ heq u v hu hv
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg (α m₁)) (norm_nonneg (α m₂)))
        linarith
    calc ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖
        ≤ ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            ((if m₁ = m₂ then (L : ℝ) * ‖α m₁‖ ^ 2 else 0) + B₂ * (‖α m₁‖ * ‖α m₂‖)) :=
          Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hbound_each m₁ hm₁ m₂ hm₂
      _ = (L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m₁ hm₁
            simp [hm₁]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hexpand (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### 3. Elementary Chebyshev Lower Bound `π(N) ≥ N / (4 * log N)` (Zero PNT) -/

lemma centralBinom_ge_four_pow (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : ∑ k ∈ range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]; norm_num
  rw [h4, ← hsum]
  calc ∑ k ∈ range (2 * m + 1), Nat.choose (2 * m) k
      ≤ ∑ _k ∈ range (2 * m + 1), Nat.choose (2 * m) m := by
        apply Finset.sum_le_sum
        intro k _
        have := Nat.choose_le_middle k (2 * m)
        simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using this
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

lemma prime_pow_multiplicity_choose_le (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ multiplicity p (Nat.choose (2 * m) m) ≤ 2 * m := by
  have hlog : multiplicity p (Nat.choose (2 * m) m) ≤ Nat.log p (2 * m) := by
    have hfac : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at this
      linarith
    have hpos_c : Nat.choose (2 * m) m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hpos_f : m.factorial ≠ 0 := Nat.factorial_ne_zero m
    have hv1 : multiplicity p (Nat.choose (2 * m) m) + 2 * multiplicity p m.factorial =
        multiplicity p (2 * m).factorial := by
      have h := congrArg (fun x => x.factorization p) hfac
      rw [Nat.factorization_mul hpos_c (mul_ne_zero hpos_f hpos_f),
          Nat.factorization_mul hpos_f hpos_f] at h
      simp only [Finsupp.add_apply, Nat.factorization_def _ hp] at h
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hb2m : Nat.log p (2 * m) < Nat.log p (2 * m) + 1 := Nat.lt_succ_self _
    have hbm : Nat.log p m < Nat.log p (2 * m) + 1 := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    have hleg2m := multiplicity_factorial hb2m
    have hlegm := multiplicity_factorial hbm
    rw [hleg2m, hlegm] at hv1
    have hdiff :
        (∑ i ∈ Ico 1 (Nat.log p (2 * m) + 1), 2 * m / p ^ i) -
        2 * (∑ i ∈ Ico 1 (Nat.log p (2 * m) + 1), m / p ^ i) ≤
        Nat.log p (2 * m) := by
      have hle : ∑ i ∈ Ico 1 (Nat.log p (2 * m) + 1), 2 * m / p ^ i ≤
          2 * (∑ i ∈ Ico 1 (Nat.log p (2 * m) + 1), m / p ^ i) +
          ∑ _i ∈ Ico 1 (Nat.log p (2 * m) + 1), 1 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hq : 2 * m / p ^ i ≤ 2 * (m / p ^ i) + 1 := by
          have hp0 : 0 < p ^ i := pow_pos hp.pos i
          have h1 : m < (m / p ^ i + 1) * p ^ i := by
            have := Nat.lt_mul_div_succ m hp0
            rwa [Nat.mul_comm] at this
          have h2 : 2 * m < (2 * (m / p ^ i) + 2) * p ^ i := by nlinarith
          have h3 : 2 * m / p ^ i < 2 * (m / p ^ i) + 2 := (Nat.div_lt_iff_lt_mul hp0).mpr h2
          omega
        exact hq
      simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one, Nat.add_sub_cancel] at hle
      omega
    omega
  exact le_trans (Nat.pow_le_pow_right hp.pos hlog) (Nat.pow_log_le_self p (by omega))

lemma centralBinom_le_pow_pi (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ≤ (2 * m) ^ ((range (2 * m + 1)).filter Nat.Prime).card := by
  have hpos : Nat.choose (2 * m) m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hprod : (Nat.choose (2 * m) m).factorization.prod (· ^ ·) = Nat.choose (2 * m) m :=
    Nat.prod_factorization_pow_eq_self hpos
  rw [← hprod, Finsupp.prod]
  have hsub : (Nat.choose (2 * m) m).factorization.support ⊆ (range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rcases hp with ⟨hprime, hdvd, _⟩
    simp only [mem_filter, mem_range]
    refine ⟨?_, hprime⟩
    have hfac_dvd : p ∣ (2 * m).factorial := by
      have hfac : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        have hsub' : 2 * m - m = m := by omega
        rw [hsub'] at this; linarith
      exact dvd_trans hdvd ⟨m.factorial * m.factorial, hfac.symm⟩
    have hle := hprime.dvd_factorial.mp hfac_dvd
    omega
  calc ∏ p ∈ (Nat.choose (2 * m) m).factorization.support,
        p ^ (Nat.choose (2 * m) m).factorization p
      ≤ ∏ _p ∈ (Nat.choose (2 * m) m).factorization.support, (2 * m) := by
        apply Finset.prod_le_prod
        intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        rw [Nat.factorization_def _ hp.1]
        exact prime_pow_multiplicity_choose_le p m hp.1 hm
    _ = (2 * m) ^ (Nat.choose (2 * m) m).factorization.support.card := by simp
    _ ≤ (2 * m) ^ ((range (2 * m + 1)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

/-- **Elementary Chebyshev Lower Bound (Zero PNT)**:
For every `N ≥ 16`, `# {p < N | p.Prime} ≥ N / (4 * log N)`. -/
theorem chebyshev_pi_lower_bound (N : ℕ) (hN : 16 ≤ N) :
    (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (((range N).filter Nat.Prime).card : ℝ) := by
  let m : ℕ := (N - 1) / 2
  have hm : 7 ≤ m := by omega
  have h2m_lt : 2 * m < N := by omega
  have h2m_ge : N - 2 ≤ 2 * m := by omega
  have hcard_le : ((range (2 * m + 1)).filter Nat.Prime).card ≤ ((range N).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hineq : (4 : ℝ) ^ m ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ (((range N).filter Nat.Prime).card) := by
    have h1 : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ ((range (2 * m + 1)).filter Nat.Prime).card :=
      le_trans (centralBinom_ge_four_pow m) (Nat.mul_le_mul_left _ (centralBinom_le_pow_pi m (by omega)))
    have h2 : (2 * m) ^ ((range (2 * m + 1)).filter Nat.Prime).card ≤
        (2 * m) ^ ((range N).filter Nat.Prime).card :=
      Nat.pow_le_pow_right (by omega) hcard_le
    have h3 : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ ((range N).filter Nat.Prime).card :=
      le_trans h1 (Nat.mul_le_mul_left _ h2)
    exact_mod_cast h3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  have hlog_ineq : (m : ℝ) * Real.log 4 ≤
      Real.log ((2 * m + 1 : ℕ) : ℝ) +
        (((range N).filter Nat.Prime).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
    have h := Real.log_le_log (by positivity) hineq
    rw [Real.log_pow, Real.log_mul (ne_of_gt h2m1_pos) (by positivity), Real.log_pow] at h
    exact h
  have hlog2m_le : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log h2m_pos (by exact_mod_cast (le_of_lt h2m_lt))
  have hlog2m1_le : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log h2m1_pos (by exact_mod_cast (by omega : 2 * m + 1 ≤ N))
  -- Need: (N : ℝ) / 4 ≤ m * log 4 - log N
  -- Note: log 4 = 2 * log 2 ≥ 2 * 0.693 = 1.386 > 1.3
  -- m ≥ (N - 2) / 2 ≥ 7/16 * N (for N ≥ 16), so m * log 4 ≥ 7/16 * 1.3 * N = 0.56875 * N
  -- And log N ≤ N / 4 for N ≥ 16 (actually log x ≤ x / 4 for x ≥ 16, since log(x/4) ≤ x/4 - 1?
  -- Even simpler: log N = 2 * log(√N) ≤ 2 * (√N - 1) ≤ 2 * √N ≤ N / 2... better: log(N/16) ≤ N/16 - 1
  -- Or simply log(x) ≤ x / 4 via Real.log_le_sub_one_of_pos applied to x / 16:
  -- log(N) = log(N/16) + 4*log 2 ≤ (N/16 - 1) + 4 * 0.7 = N/16 + 1.8 ≤ N/16 + 1.8/16 * N < 0.18 * N!)
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hlogN_ub : Real.log (N : ℝ) ≤ (N : ℝ) / 16 + 4 * Real.log 2 - 1 := by
    have h1 : Real.log ((N : ℝ) / 16) ≤ (N : ℝ) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log ((N : ℝ) / 16) = Real.log (N : ℝ) - Real.log 16 :=
      Real.log_div (ne_of_gt hN_pos) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hm_real : ((N : ℝ) - 2) / 2 ≤ (m : ℝ) := by
    have : (N : ℝ) - 2 ≤ 2 * (m : ℝ) := by
      have hcast : ((N - 2 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h2m_ge
      rw [Nat.cast_sub (by omega : 2 ≤ N)] at hcast
      push_cast at hcast; linarith
    linarith
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmain : (N : ℝ) / 4 ≤ (((range N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
    have hcard_nn : (0 : ℝ) ≤ (((range N).filter Nat.Prime).card : ℝ) := by positivity
    have hstep1 : (((range N).filter Nat.Prime).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) ≤
        (((range N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2m_le hcard_nn
    nlinarith
  rw [div_le_iff₀ (by positivity : 0 < 4 * Real.log (N : ℝ))]
  linarith

/-! ### 4. Prime-Power Stripping & Telescoping Abel Summation -/

/-- Exact prime-power stripping: for any `f : ℕ → ℂ` with `‖f n‖ ≤ 1` and `N ≥ 2`,
`‖∑_{n < N} Λ(n) f(n) - ∑_{p < N, p prime} (log p) f(p)‖ ≤ √N * log N`. -/
theorem vonMangoldt_strip_prime_powers (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) (hN : 2 ≤ N) :
    ‖(∑ n ∈ range N, ((Λ n : ℝ) : ℂ) * f n) -
      (∑ p ∈ (range N).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p)‖
      ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hdiff :
      (∑ n ∈ range N, ((Λ n : ℝ) : ℂ) * f n) -
      (∑ p ∈ (range N).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p) =
      ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ((Λ n : ℝ) : ℂ) * f n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (range N) Nat.Prime
      (fun n => ((Λ n : ℝ) : ℂ) * f n)
    have hprime_eq :
        ∑ p ∈ (range N).filter Nat.Prime, ((Λ p : ℝ) : ℂ) * f p =
        ∑ p ∈ (range N).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
    rw [hprime_eq] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  -- Bound norm by ∑_{n < N, ¬n.Prime} Λ(n)
  have hnorm :
      ‖∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ((Λ n : ℝ) : ℂ) * f n‖ ≤
      ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), Λ n := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf n)
  refine le_trans hnorm ?_
  -- Every n < N with ¬n.Prime and Λ(n) ≠ 0 is p^k with p prime, k ≥ 2, so p ≤ √N and k ≤ log_p N
  let S_pp : Finset ℕ := (range N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hfilt_eq :
      ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), Λ n = ∑ n ∈ S_pp, Λ n := by
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [S_pp, mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnot
      simp only [S_pp, mem_filter] at hn hnot
      have hnp : ¬ IsPrimePow n := fun hpp => hnot ⟨hn.1, hn.2, hpp⟩
      simp [ArithmeticFunction.vonMangoldt_apply, hnp]
  rw [hfilt_eq]
  -- Inject S_pp into Σ p ∈ (range (Nat.sqrt N + 1)).filter Nat.Prime, Ico 2 (Nat.log p N + 1)
  let Pset := (range (Nat.sqrt N + 1)).filter Nat.Prime
  let Tset := Pset.sigma (fun p => Ico 2 (Nat.log p N + 1))
  have hinj : ∑ n ∈ S_pp, Λ n ≤ ∑ q ∈ Tset, Real.log (q.1 : ℝ) := by
    have hmap : ∀ n ∈ S_pp, ∃ q ∈ Tset, q.1 ^ q.2 = n ∧ Λ n = Real.log (q.1 : ℝ) := by
      intro n hn
      simp only [S_pp, mem_filter, mem_range] at hn
      rcases hn with ⟨hnN, hnotp, hpp⟩
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hk, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hnotp; exact hnotp hp
      have hp2_le : p * p ≤ N := by
        have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        have h2 : p ^ 2 = p * p := sq p
        omega
      have hp_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp2_le
      have hk_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (le_of_lt hnN)
      refine ⟨⟨p, k⟩, ?_, rfl, ArithmeticFunction.vonMangoldt_apply_pow (by omega) |>.trans
        (ArithmeticFunction.vonMangoldt_apply_prime hp)⟩
      simp only [Tset, Pset, mem_sigma, mem_filter, mem_range, mem_Ico]
      exact ⟨⟨by omega, hp⟩, hk2, by omega⟩
    -- Use image of Tset under (p, k) ↦ p^k, which covers S_pp
    have hsub : S_pp ⊆ Tset.image (fun q => q.1 ^ q.2) := by
      intro n hn
      obtain ⟨q, hqT, hqeq, _⟩ := hmap n hn
      exact mem_image.mpr ⟨q, hqT, hqeq⟩
    calc ∑ n ∈ S_pp, Λ n
        ≤ ∑ n ∈ Tset.image (fun q => q.1 ^ q.2), Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ q ∈ Tset, Λ (q.1 ^ q.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ q ∈ Tset, Real.log (q.1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro q hq
          simp only [Tset, Pset, mem_sigma, mem_filter, mem_Ico] at hq
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hq.1.2]
  refine le_trans hinj ?_
  dsimp only [Tset]
  rw [Finset.sum_sigma]
  have hinner : ∀ p ∈ Pset,
      ∑ _k ∈ Ico 2 (Nat.log p N + 1), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : Nat.log p N + 1 - 2 ≤ Nat.log p N := by omega
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hpow : (p : ℝ) ^ (Nat.log p N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
    have hlog_pow : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hprime.pos) _) hpow
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nn) hlog_pow
  calc ∑ p ∈ Pset, ∑ _k ∈ Ico 2 (Nat.log p N + 1), Real.log (p : ℝ)
      ≤ ∑ _p ∈ Pset, Real.log (N : ℝ) := Finset.sum_le_sum hinner
    _ = (Pset.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
        -- Pset ⊆ Ico 1 (Nat.sqrt N + 1) since 0 is not prime, so Pset.card ≤ Nat.sqrt N ≤ √N
        have hPsub : Pset ⊆ Ico 1 (Nat.sqrt N + 1) := by
          intro p hp
          simp only [Pset, mem_filter, mem_range, mem_Ico] at hp ⊢
          exact ⟨hp.2.one_le, hp.1⟩
        have hcard : Pset.card ≤ Nat.sqrt N := by
          have := Finset.card_le_card hPsub
          simpa using this
        have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
          exact_mod_cast (by simpa [sq] using this)
        exact le_trans (by exact_mod_cast hcard) hsqrt

/-- **Exact Telescoping Abel Summation on a Dyadic Interval `[M, 2M)`**:
If `‖∑_{p ∈ [M, x), p prime} (log p) f(p)‖ ≤ B` for every `x ∈ [M, 2M]`, then
`‖∑_{p ∈ [M, 2M), p prime} f(p)‖ ≤ B / log M`. -/
theorem abel_remove_log_dyadic (f : ℕ → ℂ) (M : ℕ) (hM : 2 ≤ M) (B : ℝ) (_hB : 0 ≤ B)
    (hS : ∀ x : ℕ, M ≤ x → x ≤ 2 * M →
      ‖∑ p ∈ (Ico M x).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p‖ ≤ B) :
    ‖∑ p ∈ (Ico M (2 * M)).filter Nat.Prime, f p‖ ≤ B / Real.log (M : ℝ) := by
  let g : ℕ → ℂ := fun n => if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) * f n else 0
  let S : ℕ → ℂ := fun x => ∑ n ∈ Ico M x, g n
  have hS_bound : ∀ x, M ≤ x → x ≤ 2 * M → ‖S x‖ ≤ B := by
    intro x h1 h2
    have heq : S x = ∑ p ∈ (Ico M x).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p := by
      simp [S, g, Finset.sum_filter]
    rw [heq]; exact hS x h1 h2
  have hf_eq : ∑ p ∈ (Ico M (2 * M)).filter Nat.Prime, f p =
      ∑ n ∈ Ico M (2 * M), (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * g n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 : 2 ≤ n := le_trans hM (mem_Ico.mp hn).1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    by_cases hp : n.Prime
    · simp only [g, hp, ↓reduceIte]
      rw [← mul_assoc]
      have hinv : (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hlog_ne
      rw [hinv, one_mul]
    · simp [g, hp]
  rw [hf_eq]
  -- Discrete summation by parts: for any K ≥ 1,
  -- ∑_{n ∈ Ico M (M+K)} w(n) * (S(n+1) - S(n)) = w(M+K-1)*S(M+K) + ∑_{n ∈ Ico M (M+K-1)} (w(n) - w(n+1))*S(n+1)
  let w : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hsbp : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Ico M (M + K), ((w n : ℝ) : ℂ) * g n =
      ((w (M + K - 1) : ℝ) : ℂ) * S (M + K) +
        ∑ n ∈ Ico M (M + K - 1), (((w n - w (n + 1)) : ℝ) : ℂ) * S (n + 1) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.zero_add, Nat.add_sub_cancel, Ico_self, sum_empty, add_zero]
        have hIco : Ico M (M + 1) = {M} := Nat.Ico_succ_singleton M
        rw [hIco, sum_singleton]
        simp [S, hIco]
      · have hk1 : 1 ≤ k := by omega
        have hMk : M ≤ M + k := by omega
        have hstep : Ico M (M + (k + 1)) = insert (M + k) (Ico M (M + k)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnotmem : M + k ∉ Ico M (M + k) := by simp
        rw [hstep, sum_insert hnotmem, ih hk1]
        have hstep2 : Ico M (M + (k + 1) - 1) = insert (M + k - 1) (Ico M (M + k - 1)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnotmem2 : M + k - 1 ∉ Ico M (M + k - 1) := by simp
        rw [hstep2, sum_insert hnotmem2]
        have hSsucc : S (M + (k + 1)) = S (M + k) + g (M + k) := by
          simp only [S, hstep, sum_insert hnotmem, add_comm]
        have hsub1 : M + k - 1 + 1 = M + k := by omega
        have hsub2 : M + (k + 1) - 1 = M + k := by omega
        rw [hSsucc, hsub1, hsub2]
        push_cast; ring
  have h2M : 2 * M = M + M := by ring
  rw [h2M, hsbp M (by omega)]
  have hM_sub : M + M - 1 = 2 * M - 1 := by omega
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hw_nonneg : ∀ n, M ≤ n → 0 ≤ w n := by
    intro n hn
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact le_of_lt (inv_pos.mpr this)
  have hw_anti : ∀ n, M ≤ n → 0 ≤ w n - w (n + 1) := by
    intro n hn
    have h1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)
    have hinv : (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (n : ℝ))⁻¹ :=
      inv_anti₀ h1 h2
    simp only [w]; linarith
  have htele : ∑ n ∈ Ico M (M + M - 1), (w n - w (n + 1)) = w M - w (M + M - 1) := by
    have hle : M ≤ M + M - 1 := by omega
    -- Induction on length
    have hgen : ∀ d : ℕ, ∑ n ∈ Ico M (M + d), (w n - w (n + 1)) = w M - w (M + d) := by
      intro d
      induction d with
      | zero => simp
      | succ k ih =>
        have hIco : Ico M (M + (k + 1)) = insert (M + k) (Ico M (M + k)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, sum_insert (by simp), ih]
        have : M + (k + 1) = M + k + 1 := by omega
        rw [this]; ring
    have hEq : M + M - 1 = M + (M - 1) := by omega
    rw [hEq, hgen (M - 1)]
  calc ‖((w (M + M - 1) : ℝ) : ℂ) * S (M + M) +
          ∑ n ∈ Ico M (M + M - 1), (((w n - w (n + 1)) : ℝ) : ℂ) * S (n + 1)‖
      ≤ ‖((w (M + M - 1) : ℝ) : ℂ) * S (M + M)‖ +
          ‖∑ n ∈ Ico M (M + M - 1), (((w n - w (n + 1)) : ℝ) : ℂ) * S (n + 1)‖ :=
        norm_add_le _ _
    _ ≤ w (M + M - 1) * B + ∑ n ∈ Ico M (M + M - 1), (w n - w (n + 1)) * B := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg _ (by omega))]
          exact mul_le_mul_of_nonneg_left (hS_bound (M + M) (by omega) (by omega)) (hw_nonneg _ (by omega))
        · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
          have hn1 : M ≤ n := (mem_Ico.mp hn).1
          have hn2 : n + 1 ≤ 2 * M := by have := (mem_Ico.mp hn).2; omega
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_anti n hn1)]
          exact mul_le_mul_of_nonneg_left (hS_bound (n + 1) (by omega) hn2) (hw_anti n hn1)
    _ = w M * B := by
        rw [← Finset.sum_mul, htele]; ring
    _ = B / Real.log (M : ℝ) := by simp [w, div_eq_inv_mul]

/-! ### 5. Prime Half of `H4.Spec.gelfond` for EVERY Base `b ≥ 2` and EVERY `d ≥ 2` -/

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  simp only [e]
  have h : 2 * Real.pi * Complex.I * ((z : ℝ) : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp only [e]
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma finite_fourier_mod (m : ℕ) (hm : 1 ≤ m) (x r : ℕ) :
    (if x % m = r % m then (1 : ℂ) else 0) =
      ((m : ℂ)⁻¹) * ∑ j ∈ range m, e (((j : ℝ) / (m : ℝ)) * ((x : ℝ) - (r : ℝ))) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ j : ℕ, e (((j : ℝ) / (m : ℝ)) * ((x : ℝ) - (r : ℝ))) =
      (e (((x : ℝ) - (r : ℝ)) / (m : ℝ))) ^ j := by
    intro j; simp only [e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  by_cases hmod : x % m = r % m
  · simp only [hmod, ↓reduceIte]
    have hdiv : ((m : ℤ) ∣ ((x : ℤ) - (r : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have : (x : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by exact_mod_cast hmod
      rw [this, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hdiv
    have hq_real : ((x : ℝ) - (r : ℝ)) / (m : ℝ) = (q : ℝ) := by
      have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [div_eq_iff hm_r]
      have : ((x : ℝ) - (r : ℝ)) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      linarith
    rw [hq_real, e_int]; simp [hm0]
  · simp only [hmod, ↓reduceIte]
    let ζ : ℂ := e (((x : ℝ) - (r : ℝ)) / (m : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      simp only [ζ, e, Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (((x : ℝ) - (r : ℝ)) / (m : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * (((x : ℝ) - (r : ℝ)) / (m : ℝ) : ℂ)
            = (q : ℂ) * (2 * Real.pi * Complex.I) := by convert hq using 1; push_cast; ring
          _ = 2 * Real.pi * Complex.I * (q : ℂ) := by ring
      have hq_real : ((x : ℝ) - (r : ℝ)) / (m : ℝ) = (q : ℝ) := by exact_mod_cast hq'
      have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hxm : (x : ℤ) - (r : ℤ) = (m : ℤ) * q := by
        have : (x : ℝ) - (r : ℝ) = (m : ℝ) * (q : ℝ) := by
          rwa [div_eq_iff hm_r, mul_comm] at hq_real
        exact_mod_cast this
      have hmod' : x % m = r % m := by
        have : (x : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by
          have : (x : ℤ) = (r : ℤ) + (m : ℤ) * q := by omega
          rw [this, Int.add_mul_emod_self_left]
        exact_mod_cast this
      exact hmod hmod'
    have hζ_pow : ζ ^ m = 1 := by
      simp only [ζ, e, ← Complex.exp_natCast_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * ((((x : ℝ) - (r : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
          (((x : ℤ) - (r : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hm0]
      rw [harg]; simpa using Complex.exp_int_mul_two_pi_mul_I ((x : ℤ) - (r : ℤ))
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

lemma coprime_nonint_freq {b m j : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime m (b - 1))
    (hj1 : 1 ≤ j) (hjm : j < m) :
    ∀ z : ℤ, ((b : ℝ) - 1) * ((j : ℝ) / (m : ℝ)) ≠ z := by
  intro z hz
  have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : ((b : ℝ) - 1) * (j : ℝ) = (z : ℝ) * (m : ℝ) := by
    have hmul := congrArg (· * (m : ℝ)) hz
    rw [mul_assoc, div_mul_cancel₀ _ hm_r] at hmul; exact hmul
  have h2 : ((b - 1 : ℕ) : ℤ) * (j : ℤ) = z * (m : ℤ) := by
    have : ((b - 1 : ℕ) : ℝ) * (j : ℝ) = (z : ℝ) * (m : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; exact h1
    exact_mod_cast this
  have hdvd : (m : ℤ) ∣ ((b - 1 : ℕ) : ℤ) * (j : ℤ) := ⟨z, by linarith⟩
  have hdvd_nat : m ∣ (b - 1) * j := by exact_mod_cast hdvd
  have hle : m ≤ j := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd_nat)
  omega

lemma sum_Ico_split_mid' {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a a' m : ℕ) :
    ∑ n ∈ Ico a a', f n =
      (∑ n ∈ Ico a (min a' m), f n) + (∑ n ∈ Ico (max a m) a', f n) := by
  by_cases hle : a ≤ a'
  · by_cases h1 : m ≤ a
    · rw [min_eq_right (le_trans h1 hle), max_eq_left h1, Ico_eq_empty_of_le h1, sum_empty, zero_add]
    · by_cases h2 : a' ≤ m
      · rw [min_eq_left h2, max_eq_right (le_of_not_ge h1), Ico_eq_empty_of_le h2, sum_empty, add_zero]
      · rw [min_eq_right (le_of_not_ge h2), max_eq_right (le_of_not_ge h1)]
        exact (Finset.sum_Ico_consecutive f (le_of_not_ge h1) (le_of_not_ge h2)).symm
  · have hlt : a' ≤ a := le_of_not_ge hle
    simp [Ico_eq_empty_of_le hlt,
          Ico_eq_empty_of_le (le_trans (min_le_left a' m) hlt),
          Ico_eq_empty_of_le (le_trans hlt (le_max_left a m))]

lemma sum_Ico_dyadic_partition' {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (J X a a' : ℕ) (ha : X ≤ a) (ha' : a' ≤ 2 ^ (J + 1) * X) :
    ∑ n ∈ Ico a a', f n =
      ∑ j ∈ range (J + 1), ∑ n ∈ Ico (max a (2 ^ j * X)) (min a' (2 ^ (j + 1) * X)), f n := by
  induction J generalizing a' with
  | zero =>
    have ha'' : a' ≤ 2 * X := by simpa using ha'
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, range_one, sum_singleton]
    rw [max_eq_left ha, min_eq_left ha'']
  | succ J ih =>
    rw [sum_range_succ, sum_Ico_split_mid' f a a' (2 ^ (J + 1) * X)]
    rw [ih (min a' (2 ^ (J + 1) * X)) (min_le_right _ _)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hpow : 2 ^ (j + 1) * X ≤ 2 ^ (J + 1) * X :=
        Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt (mem_range.mp hj)))
      rw [min_assoc, min_eq_right hpow]
    · rw [min_eq_left ha']

lemma sum_range_of_dyadic_bound' (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (c C : ℝ) (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) (hC_nn : 0 ≤ C) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hdyad : ∀ M : ℕ, M₀ ≤ M → ∀ a' : ℕ, M ≤ a' → a' ≤ 2 * M →
      ‖∑ n ∈ Ico M a', f n‖ ≤ C * (M : ℝ) ^ (1 - c)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, M₀ ≤ N →
      ‖∑ n ∈ range N, f n‖ ≤ (M₀ : ℝ) + K * (N : ℝ) ^ (1 - c) := by
  let r : ℝ := (2 : ℝ) ^ (1 - c)
  have hr_gt1 : 1 < r := by
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
    rw [this]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  refine ⟨C * r / (r - 1), by positivity, ?_⟩
  intro N hN
  rw [← Nat.Ico_zero_eq_range, sum_Ico_split_mid' f 0 N M₀, min_eq_right hN, max_eq_right (Nat.zero_le M₀)]
  have hhead : ‖∑ n ∈ Ico 0 M₀, f n‖ ≤ (M₀ : ℝ) := by
    calc ‖∑ n ∈ Ico 0 M₀, f n‖ ≤ ∑ n ∈ Ico 0 M₀, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ico 0 M₀, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hf n)
      _ = (M₀ : ℝ) := by simp
  let J : ℕ := Nat.log 2 (N / M₀)
  have hN_le : N ≤ 2 ^ (J + 1) * M₀ := by
    have hlt : N / M₀ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N / M₀)
    have h2 : N < (N / M₀ + 1) * M₀ := by
      have := Nat.lt_mul_div_succ N (by omega : 0 < M₀); rwa [Nat.mul_comm] at this
    exact le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul_right M₀ hlt))
  have h2J_le : 2 ^ J * M₀ ≤ N := by
    have hdiv_pos : N / M₀ ≠ 0 := by
      have : 1 ≤ N / M₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
    exact le_trans (Nat.mul_le_mul_right M₀ (Nat.pow_log_le_self 2 hdiv_pos)) (Nat.div_mul_le_self N M₀)
  have htail : ‖∑ n ∈ Ico M₀ N, f n‖ ≤ (C * r / (r - 1)) * (N : ℝ) ^ (1 - c) := by
    rw [sum_Ico_dyadic_partition' f J M₀ M₀ N (le_refl M₀) hN_le]
    have hterm : ∀ j ∈ range (J + 1),
        ‖∑ n ∈ Ico (max M₀ (2 ^ j * M₀)) (min N (2 ^ (j + 1) * M₀)), f n‖ ≤
          C * ((2 ^ j * M₀ : ℕ) : ℝ) ^ (1 - c) := by
      intro j _
      have hM : M₀ ≤ 2 ^ j * M₀ := Nat.le_mul_of_pos_left M₀ (Nat.pow_pos (by norm_num))
      have h2j : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by ring
      rw [max_eq_right hM]
      by_cases hle : 2 ^ j * M₀ ≤ min N (2 ^ (j + 1) * M₀)
      · exact hdyad (2 ^ j * M₀) hM (min N (2 ^ (j + 1) * M₀)) hle (by rw [← h2j]; exact min_le_right _ _)
      · rw [Ico_eq_empty_of_le (le_of_not_ge hle), sum_empty, norm_zero]
        positivity
    have hsum1 := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
    have hgeom : ∑ j ∈ range (J + 1), C * ((2 ^ j * M₀ : ℕ) : ℝ) ^ (1 - c)
        = C * (M₀ : ℝ) ^ (1 - c) * ∑ j ∈ range (J + 1), r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hcast : ((2 ^ j * M₀ : ℕ) : ℝ) = (2 : ℝ) ^ j * (M₀ : ℝ) := by push_cast; rfl
      rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
      have hrj : ((2 : ℝ) ^ j) ^ (1 - c) = r ^ j := by
        simp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [hrj]; ring
    have hgeom_le : ∑ j ∈ range (J + 1), r ^ j ≤ r ^ (J + 1) / (r - 1) := by
      rw [geom_sum_eq (ne_of_gt hr_gt1)]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_sub_pos)
    have hrJ : (M₀ : ℝ) ^ (1 - c) * r ^ (J + 1) ≤ r * (N : ℝ) ^ (1 - c) := by
      have h1 : (M₀ : ℝ) ^ (1 - c) * r ^ J = ((2 ^ J * M₀ : ℕ) : ℝ) ^ (1 - c) := by
        have hcast : ((2 ^ J * M₀ : ℕ) : ℝ) = (2 : ℝ) ^ J * (M₀ : ℝ) := by push_cast; rfl
        rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
        have hrJ' : ((2 : ℝ) ^ J) ^ (1 - c) = r ^ J := by
          simp only [r]
          rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hrJ']; ring
      have h2 : ((2 ^ J * M₀ : ℕ) : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2J_le) (by linarith)
      calc (M₀ : ℝ) ^ (1 - c) * r ^ (J + 1) = r * ((M₀ : ℝ) ^ (1 - c) * r ^ J) := by rw [pow_succ]; ring
        _ = r * ((2 ^ J * M₀ : ℕ) : ℝ) ^ (1 - c) := by rw [h1]
        _ ≤ r * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ‖∑ j ∈ range (J + 1),
            ∑ n ∈ Ico (max M₀ (2 ^ j * M₀)) (min N (2 ^ (j + 1) * M₀)), f n‖
        ≤ C * (M₀ : ℝ) ^ (1 - c) * ∑ j ∈ range (J + 1), r ^ j := by rw [← hgeom]; exact hsum1
      _ ≤ C * (M₀ : ℝ) ^ (1 - c) * (r ^ (J + 1) / (r - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = (C / (r - 1)) * ((M₀ : ℝ) ^ (1 - c) * r ^ (J + 1)) := by ring
      _ ≤ (C / (r - 1)) * (r * (N : ℝ) ^ (1 - c)) :=
          mul_le_mul_of_nonneg_left hrJ (by positivity)
      _ = (C * r / (r - 1)) * (N : ℝ) ^ (1 - c) := by ring
  exact le_trans (norm_add_le _ _) (add_le_add hhead htail)

lemma tendsto_finset_sum_zero' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ → ℝ) (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N => ∑ i ∈ s, g i N) Filter.atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hg a (mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have hsum : (fun N => ∑ i ∈ insert a s, g i N) = (fun N => g a N + ∑ i ∈ s, g i N) := by
      ext N; exact Finset.sum_insert ha
    rw [hsum]; simpa using h1.add h2

/-- Helper: `log x ≤ (1/ε) * x^ε` for `x ≥ 1` and `ε > 0`. -/
lemma log_le_rpow_div (x ε : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  rw [Real.log_rpow hx0] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- **Main Theorem (`gelfond_primes_all_bases`)**:
Complete prime half of `H4.Spec.gelfond` for EVERY base `b ≥ 2`, EVERY `P : ℤ[X]` with
`2 ≤ P.natDegree` and `0 < P.leadingCoeff`, EVERY `m ≥ 1` with `Nat.Coprime m (b - 1)`,
and EVERY `r : ℕ`, deduced unconditionally from `H4.Spec.primes` (`Weight.vonMangoldt`)
without needing the Prime Number Theorem! -/
theorem gelfond_primes_all_bases (hPrimes : PrimesSpecVonMangoldt)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
          (((range N).filter Nat.Prime).card : ℝ)))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  -- Step 1: For each 1 ≤ j < m, get power-saving bound on ∑_{p < N, p prime} e((j/m) s_b(P(p)))
  have hfreq : ∀ j : ℕ, 1 ≤ j → j < m →
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ M₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, M₀ ≤ N →
        ‖∑ p ∈ (range N).filter Nat.Prime,
            e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖
          ≤ (M₀ : ℝ) + K * (N : ℝ) ^ (1 - c) := by
    intro j hj1 hjm
    have hγ := coprime_nonint_freq hb hcop hj1 hjm
    obtain ⟨c, hc_pos, C, N₀, hbound⟩ :=
      hPrimes b hb P hd hlead ((j : ℝ) / (m : ℝ)) hγ 0
    let c' : ℝ := min c (1 / 4)
    have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
    have hc'_le : c' ≤ 1 / 4 := min_le_right _ _
    let C₁ : ℝ := max C 0 + 16
    have hC₁_nn : 0 ≤ C₁ := by positivity
    let M₀ : ℕ := max N₀ 3
    have hM₀_3 : 3 ≤ M₀ := le_max_right _ _
    let f : ℕ → ℂ := fun n => e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))
    let f_prime : ℕ → ℂ := fun n => if n.Prime then f n else 0
    -- Dyadic bound on ∑_{p ∈ [M, a'), p prime} f(p) for M ≤ a' ≤ 2M
    have hdyad : ∀ M : ℕ, M₀ ≤ M → ∀ a' : ℕ, M ≤ a' → a' ≤ 2 * M →
        ‖∑ n ∈ Ico M a', f_prime n‖ ≤ C₁ * (M : ℝ) ^ (1 - c') := by
      intro M hM a' ha1 ha2
      -- Note: we apply abel_remove_log_dyadic to f_cut n = if n < a' then f n else 0!
      let f_cut : ℕ → ℂ := fun n => if n < a' then f n else 0
      have hf_cut_eq : ∑ n ∈ Ico M a', f_prime n = ∑ p ∈ (Ico M (2 * M)).filter Nat.Prime, f_cut p := by
        rw [Finset.sum_filter]
        have hsub : Ico M a' ⊆ Ico M (2 * M) := Finset.Ico_subset_Ico_right ha2
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro n hn
          have hlt : n < a' := (mem_Ico.mp hn).2
          by_cases hp : n.Prime <;> simp [f_prime, f_cut, hp, hlt]
        · intro n hn hnot
          have hge : a' ≤ n := by
            simp only [mem_Ico] at hn hnot; omega
          simp [f_cut, not_lt.mpr hge]
      rw [hf_cut_eq]
      have hM3 : 3 ≤ M := le_trans hM₀_3 hM
      have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
        have h1 : Real.exp 1 ≤ (M : ℝ) := by
          have := Real.exp_one_lt_d9
          have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
          linarith
        have := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at this
      have hS_bound : ∀ x : ℕ, M ≤ x → x ≤ 2 * M →
          ‖∑ p ∈ (Ico M x).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f_cut p‖
            ≤ C₁ * (M : ℝ) ^ (1 - c') := by
        intro x hx1 hx2
        let y := min x a'
        have hy1 : M ≤ y := le_min hx1 ha1
        have hy2 : y ≤ 2 * M := le_trans (min_le_left _ _) hx2
        have hcut_sum :
            ∑ p ∈ (Ico M x).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f_cut p =
            ∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p := by
          rw [Finset.sum_filter, Finset.sum_filter]
          have hsub : Ico M y ⊆ Ico M x := Finset.Ico_subset_Ico_right (min_le_left _ _)
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro n hn
            have hlt : n < a' := lt_of_lt_of_le (mem_Ico.mp hn).2 (min_le_right _ _)
            by_cases hp : n.Prime <;> simp [f_cut, hp, hlt]
          · intro n hn hnot
            have hge : a' ≤ n := by
              simp only [mem_Ico, y, lt_min_iff] at hn hnot; omega
            simp [f_cut, not_lt.mpr hge]
        rw [hcut_sum]
        -- Compare ∑_{p ∈ [M, y)} (log p) f(p) with ∑_{n ∈ [M, y)} Λ(n) f(n)
        have hvm := hbound M (le_trans (le_max_left _ _) hM) M y (le_refl M) hy2 0 (by simp)
        simp only [Polynomial.eval_zero, add_zero] at hvm
        -- Prime power difference on [M, y) is bounded by difference on range y minus range M
        have hpp_y := vonMangoldt_strip_prime_powers f (fun n => by rw [norm_e]) y (by omega)
        have hpp_M := vonMangoldt_strip_prime_powers f (fun n => by rw [norm_e]) M (by omega)
        have hdiff_Ico :
            (∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n) -
            (∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p) =
            ((∑ n ∈ range y, ((Λ n : ℝ) : ℂ) * f n) -
             (∑ p ∈ (range y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p)) -
            ((∑ n ∈ range M, ((Λ n : ℝ) : ℂ) * f n) -
             (∑ p ∈ (range M).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p)) := by
          have h1 : ∑ n ∈ range y, ((Λ n : ℝ) : ℂ) * f n =
              (∑ n ∈ range M, ((Λ n : ℝ) : ℂ) * f n) + (∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n) := by
            rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
            exact (Finset.sum_Ico_consecutive _ (Nat.zero_le M) hy1).symm
          have h2 : ∑ p ∈ (range y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p =
              (∑ p ∈ (range M).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p) +
              (∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p) := by
            simp_rw [Finset.sum_filter, ← Nat.Ico_zero_eq_range]
            exact (Finset.sum_Ico_consecutive _ (Nat.zero_le M) hy1).symm
          rw [h1, h2]; ring
        have htri :
            ‖∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p‖ ≤
            ‖∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n‖ +
            Real.sqrt (y : ℝ) * Real.log (y : ℝ) + Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
          have hA : ∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p =
              (∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n) -
              ((∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n) -
               (∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p)) := by ring
          rw [hA]
          refine le_trans (norm_sub_le _ _) ?_
          rw [hdiff_Ico]
          have hsub := le_trans (norm_sub_le _ _) (add_le_add hpp_y hpp_M)
          linarith
        -- Bound √y log y + √M log M ≤ 16 * M^(3/4) ≤ 16 * M^(1 - c')
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        have hy_le : (y : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hy2
        have hsqrt_y : Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
          calc Real.sqrt (y : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt hy_le
            _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * Real.sqrt (M : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hlog_y : Real.log (y : ℝ) ≤ 4 * (2 * (M : ℝ)) ^ (1 / 4 : ℝ) := by
          have h1 : Real.log (y : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le
          have h2 := log_le_rpow_div (2 * (M : ℝ)) (1 / 4) (by linarith) (by norm_num)
          linarith
        have h2M_rpow : (2 * (M : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hsqrt_rpow : Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
          congr 1; norm_num
        have hpp_bound : Real.sqrt (y : ℝ) * Real.log (y : ℝ) + Real.sqrt (M : ℝ) * Real.log (M : ℝ)
            ≤ 16 * (M : ℝ) ^ (3 / 4 : ℝ) := by
          have hlogM_le_y : Real.log (M : ℝ) ≤ Real.log (y : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast hy1)
          have hlog_y' : Real.log (y : ℝ) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by linarith
          -- Wait: 2*√M * 8*M^(1/4) + √M * 8*M^(1/4) = 24*M^(3/4); let's tighten using √2 ≤ 1.5 and 2^(1/4) ≤ 1.25
          -- Even simpler: √y ≤ 2*√M and log(2M) ≤ 2*(2M)^(1/4)... wait: (2*1 + 1)*8 = 24, so let's bound
          -- log(2M) = log 2 + log M ≤ 1 + 4*M^(1/4) ≤ 5*M^(1/4), then (2 + 1)*5 = 15 ≤ 16!
          have hlogM4 : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            have := log_le_rpow_div (M : ℝ) (1 / 4) hM_ge1 (by norm_num); linarith
          have hlog2M : Real.log (y : ℝ) ≤ 5 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            have h1 : Real.log (y : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le
            rw [Real.log_mul (by norm_num) (by linarith)] at h1
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have hM14 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
              Real.one_le_rpow hM_ge1 (by norm_num)
            linarith
          have hterm1 : Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ 10 * (M : ℝ) ^ (3 / 4 : ℝ) := by
            calc Real.sqrt (y : ℝ) * Real.log (y : ℝ)
                ≤ (2 * Real.sqrt (M : ℝ)) * (5 * (M : ℝ) ^ (1 / 4 : ℝ)) :=
                  mul_le_mul hsqrt_y hlog2M (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))) (by positivity)
              _ = 10 * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ = 10 * (M : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt_rpow]
          have hterm2 : Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (3 / 4 : ℝ) := by
            calc Real.sqrt (M : ℝ) * Real.log (M : ℝ)
                ≤ Real.sqrt (M : ℝ) * (4 * (M : ℝ) ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlogM4 (Real.sqrt_nonneg _)
              _ = 4 * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ = 4 * (M : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt_rpow]
          have hM34_nn : (0 : ℝ) ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by positivity
          linarith
        have hpow_c : (M : ℝ) ^ (1 - c) ≤ (M : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith [min_le_left c (1 / 4)])
        have hpow_34 : (M : ℝ) ^ (3 / 4 : ℝ) ≤ (M : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
        have hvm' : ‖∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n‖ ≤ max C 0 * (M : ℝ) ^ (1 - c') := by
          calc ‖∑ n ∈ Ico M y, ((Λ n : ℝ) : ℂ) * f n‖ ≤ C * (M : ℝ) ^ (1 - c) := hvm
            _ ≤ max C 0 * (M : ℝ) ^ (1 - c) :=
                mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
            _ ≤ max C 0 * (M : ℝ) ^ (1 - c') :=
                mul_le_mul_of_nonneg_left hpow_c (le_max_right C 0)
        have hpow_34_mul : 16 * (M : ℝ) ^ (3 / 4 : ℝ) ≤ 16 * (M : ℝ) ^ (1 - c') :=
          mul_le_mul_of_nonneg_left hpow_34 (by norm_num)
        calc ‖∑ p ∈ (Ico M y).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p‖
            ≤ max C 0 * (M : ℝ) ^ (1 - c') + 16 * (M : ℝ) ^ (3 / 4 : ℝ) := by linarith
          _ ≤ max C 0 * (M : ℝ) ^ (1 - c') + 16 * (M : ℝ) ^ (1 - c') := by linarith
          _ = C₁ * (M : ℝ) ^ (1 - c') := by simp only [C₁]; ring
      have habel := abel_remove_log_dyadic f_cut M (by omega) (C₁ * (M : ℝ) ^ (1 - c')) (by positivity) hS_bound
      exact le_trans habel (div_le_self (by positivity) hlogM_ge1)
    obtain ⟨K, hK_nn, hK⟩ := sum_range_of_dyadic_bound' f_prime
      (fun n => by by_cases hp : n.Prime <;> simp [f_prime, f, hp, norm_e])
      c' C₁ hc'_pos (by linarith) hC₁_nn M₀ (by omega) hdyad
    refine ⟨c', hc'_pos, hc'_le, M₀, K, hK_nn, ?_⟩
    intro N hN
    have heq : ∑ p ∈ (range N).filter Nat.Prime, f p = ∑ n ∈ range N, f_prime n := by
      rw [Finset.sum_filter]
    rw [heq]; exact hK N hN
  -- Step 2: Each frequency term / π(N) → 0 using Chebyshev's lower bound π(N) ≥ N / (4 log N)
  have hterm_tendsto : ∀ j ∈ Ico 1 m,
      Filter.Tendsto (fun N : ℕ =>
        ‖∑ p ∈ (range N).filter Nat.Prime,
            e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ /
          (((range N).filter Nat.Prime).card : ℝ))
      Filter.atTop (nhds 0) := by
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjm⟩
    obtain ⟨c, hc_pos, hc_le, M₀, K, hK_nn, hbound⟩ := hfreq j hj1 hjm
    let ε : ℝ := c / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    refine squeeze_zero_norm'
      (a := fun N : ℕ => (4 * (M₀ : ℝ) / ε) * (N : ℝ) ^ (-(1 - ε)) +
        (4 * K / ε) * (N : ℝ) ^ (-ε)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max M₀ 16)] with N hN
      have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hcheb := chebyshev_pi_lower_bound N hN16
      have hpi_pos : (0 : ℝ) < (((range N).filter Nat.Prime).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hcheb
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hpi_pos))]
      have hb1 := hbound N (le_trans (le_max_left _ _) hN)
      have hdiv1 :
          ‖∑ p ∈ (range N).filter Nat.Prime,
              e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ /
            (((range N).filter Nat.Prime).card : ℝ) ≤
          ((M₀ : ℝ) + K * (N : ℝ) ^ (1 - c)) * (4 * Real.log (N : ℝ) / (N : ℝ)) := by
        calc ‖∑ p ∈ (range N).filter Nat.Prime,
                e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ /
              (((range N).filter Nat.Prime).card : ℝ)
            ≤ ((M₀ : ℝ) + K * (N : ℝ) ^ (1 - c)) / (((range N).filter Nat.Prime).card : ℝ) :=
              div_le_div_of_nonneg_right hb1 (le_of_lt hpi_pos)
          _ ≤ ((M₀ : ℝ) + K * (N : ℝ) ^ (1 - c)) / ((N : ℝ) / (4 * Real.log (N : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hcheb
          _ = ((M₀ : ℝ) + K * (N : ℝ) ^ (1 - c)) * (4 * Real.log (N : ℝ) / (N : ℝ)) := by
              rw [div_div_eq_mul_div, mul_div_assoc]
      have hlog_ub : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := log_le_rpow_div (N : ℝ) ε hN_ge1 hε_pos
      have h1 : (M₀ : ℝ) * (4 * Real.log (N : ℝ) / (N : ℝ)) ≤
          (4 * (M₀ : ℝ) / ε) * (N : ℝ) ^ (-(1 - ε)) := by
        have hrpow : (N : ℝ) ^ ε / (N : ℝ) = (N : ℝ) ^ (-(1 - ε)) := by
          calc (N : ℝ) ^ ε / (N : ℝ) = (N : ℝ) ^ ε / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (ε - 1) := (Real.rpow_sub hN_pos ε 1).symm
            _ = (N : ℝ) ^ (-(1 - ε)) := by congr 1; ring
        calc (M₀ : ℝ) * (4 * Real.log (N : ℝ) / (N : ℝ))
            ≤ (M₀ : ℝ) * (4 * ((N : ℝ) ^ ε / ε) / (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
              linarith
          _ = (4 * (M₀ : ℝ) / ε) * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
          _ = (4 * (M₀ : ℝ) / ε) * (N : ℝ) ^ (-(1 - ε)) := by rw [hrpow]
      have h2 : K * (N : ℝ) ^ (1 - c) * (4 * Real.log (N : ℝ) / (N : ℝ)) ≤
          (4 * K / ε) * (N : ℝ) ^ (-ε) := by
        have hrpow : (N : ℝ) ^ (1 - c) * (N : ℝ) ^ ε / (N : ℝ) = (N : ℝ) ^ (-ε) := by
          calc (N : ℝ) ^ (1 - c) * (N : ℝ) ^ ε / (N : ℝ)
              = (N : ℝ) ^ (1 - c + ε) / (N : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hN_pos, Real.rpow_one]
            _ = (N : ℝ) ^ (1 - c + ε - 1) := (Real.rpow_sub hN_pos (1 - c + ε) 1).symm
            _ = (N : ℝ) ^ (-ε) := by congr 1; dsimp [ε]; ring
        calc K * (N : ℝ) ^ (1 - c) * (4 * Real.log (N : ℝ) / (N : ℝ))
            ≤ K * (N : ℝ) ^ (1 - c) * (4 * ((N : ℝ) ^ ε / ε) / (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
              linarith
          _ = (4 * K / ε) * ((N : ℝ) ^ (1 - c) * (N : ℝ) ^ ε / (N : ℝ)) := by ring
          _ = (4 * K / ε) * (N : ℝ) ^ (-ε) := by rw [hrpow]
      linarith
    · have ht1 : Filter.Tendsto (fun N : ℕ => (4 * (M₀ : ℝ) / ε) * (N : ℝ) ^ (-(1 - ε)))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop (by dsimp [ε]; linarith : 0 < 1 - ε)).comp
          tendsto_natCast_atTop_atTop
        simpa using h.const_mul (4 * (M₀ : ℝ) / ε)
      have ht2 : Filter.Tendsto (fun N : ℕ => (4 * K / ε) * (N : ℝ) ^ (-ε))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop hε_pos).comp tendsto_natCast_atTop_atTop
        simpa using h.const_mul (4 * K / ε)
      simpa using ht1.add ht2
  -- Step 3: Finite Fourier inversion modulo m over primes p < N
  have hsum_tendsto : Filter.Tendsto (fun N : ℕ =>
      (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
        ‖∑ p ∈ (range N).filter Nat.Prime,
            e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ /
          (((range N).filter Nat.Prime).card : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finset_sum_zero' (Ico 1 m) _ hterm_tendsto
    simpa using hsum.const_mul (1 / (m : ℝ))
  rw [Metric.tendsto_atTop] at hsum_tendsto ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsum_tendsto ε hε
  refine ⟨max N₁ 16, ?_⟩
  intro N hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hpi_pos : (0 : ℝ) < (((range N).filter Nat.Prime).card : ℝ) := by
    have hcheb := chebyshev_pi_lower_bound N hN16
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact lt_of_lt_of_le (by positivity) hcheb
  let P_N := (range N).filter Nat.Prime
  have hpi_ne : (P_N.card : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hpi_pos)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
  let S_N : ℂ := ∑ j ∈ Ico 1 m,
    e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
      ∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))
  have hf_diff :
      (((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
        (P_N.card : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ) =
      ((m : ℂ) * (P_N.card : ℂ))⁻¹ * S_N := by
    have hfilt_eq :
        (range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m) =
        P_N.filter (fun p : ℕ => sb b (P.eval (p : ℤ)) % m = r % m) := by
      ext p; simp [P_N, and_assoc]
    have hcard :
        ((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℂ)) =
        ∑ p ∈ P_N, (if sb b (P.eval (p : ℤ)) % m = r % m then (1 : ℂ) else 0) := by
      rw [hfilt_eq]; simp [Finset.sum_boole]
    have hfour :
        ∑ p ∈ P_N, (if sb b (P.eval (p : ℤ)) % m = r % m then (1 : ℂ) else 0) =
        ((m : ℂ)⁻¹) * ∑ j ∈ range m,
          e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
            ∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ)) := by
      simp_rw [finite_fourier_mod m hm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← e_add]; congr 1; ring
    have hsplit0 : ∑ j ∈ range m,
          e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
            ∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ)) =
        (P_N.card : ℂ) + S_N := by
      rw [← Nat.Ico_zero_eq_range, sum_Ico_split_mid' _ 0 m 1, min_eq_right hm, max_eq_right (Nat.zero_le 1)]
      congr 1
      have h0 : Ico 0 1 = {0} := by decide
      rw [h0, sum_singleton]; simp [e]
    calc (((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
            (P_N.card : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ)
        = ((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℂ)) /
            (P_N.card : ℂ) - 1 / (m : ℂ) := by push_cast; rfl
      _ = ((m : ℂ)⁻¹ * ((P_N.card : ℂ) + S_N)) / (P_N.card : ℂ) - 1 / (m : ℂ) := by
            rw [hcard, hfour, hsplit0]
      _ = ((m : ℂ) * (P_N.card : ℂ))⁻¹ * S_N := by
            field_simp [hm_ne, hpi_ne]; ring
  rw [Real.dist_eq]
  have hnorm_eq :
      |((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
        (P_N.card : ℝ)) - (1 / (m : ℝ))| =
      ‖(((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
        (P_N.card : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hf_diff, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hle : ((m : ℝ) * (P_N.card : ℝ))⁻¹ * ‖S_N‖ ≤
      (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
        ‖∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ / (P_N.card : ℝ) := by
    have h1 : ‖S_N‖ ≤
        ∑ j ∈ Ico 1 m, ‖∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_e, one_mul]
    calc ((m : ℝ) * (P_N.card : ℝ))⁻¹ * ‖S_N‖
        ≤ ((m : ℝ) * (P_N.card : ℝ))⁻¹ *
          ∑ j ∈ Ico 1 m, ‖∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
          ‖∑ p ∈ P_N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (p : ℤ)) : ℝ))‖ / (P_N.card : ℝ) := by
          rw [← Finset.sum_div]; field_simp [ne_of_gt hm_pos, ne_of_gt hpi_pos]
  have hlt := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun j _ => div_nonneg (norm_nonneg _) (le_of_lt hpi_pos)))] at hlt
  exact lt_of_le_of_lt hle hlt

/-! ### 6. Exact Bilinear Vaughan Assembly on `[a, a')` (Shift-Free Type I / Type II) -/

private lemma vaughan_term1_swap (a a' U : ℕ) (_hU : 1 ≤ U) (ha : 1 ≤ a) (F : ℕ → ℂ) :
    ∑ n ∈ Ico a a',
        ((∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * F n =
      ∑ d ∈ Ico 1 (U + 1), ((μ d : ℝ) : ℂ) *
        ∑ k ∈ Ico ((a + d - 1) / d) ((a' + d - 1) / d), ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k) := by
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    rcases p with ⟨n, d⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨han, hna'⟩, ⟨hd_dvd, hn0⟩, hdU⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    refine ⟨⟨hd1, by omega⟩, (ceil_div_le_iff' hd1).mpr (by omega), (lt_ceil_div_iff' hd1).mpr (by omega)⟩
  · intro q hq
    rcases q with ⟨d, k⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, hdU⟩, hklo, hkhi⟩
    have hlo : a ≤ d * k := (ceil_div_le_iff' hd1).mp hklo
    have hhi : d * k < a' := (lt_ceil_div_iff' hd1).mp hkhi
    refine ⟨⟨hlo, hhi⟩, ⟨dvd_mul_right d k, by omega⟩, by omega⟩
  · intro p hp
    rcases p with ⟨n, d⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    ext
    · exact Nat.mul_div_cancel' hp.2.1.1
    · rfl
  · intro q hq
    rcases q with ⟨d, k⟩
    simp only [mem_sigma, mem_Ico] at hq
    ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left k (by omega : 0 < d))
  · intro p hp
    rcases p with ⟨n, d⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.1]; ring

private lemma vaughan_term2_group (n U V : ℕ) (hn0 : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (· ≤ U),
        (μ d : ℝ) * ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e =
      ∑ m ∈ n.divisors.filter (· ≤ U * V),
        ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.2, q.1 / q.2⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    rcases p with ⟨d, e⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨⟨hd_dvd, _⟩, hdU⟩, ⟨⟨he_dvd, _⟩, heV⟩⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd; exact hn0 hd_dvd
    have hde_dvd : d * e ∣ n := by
      obtain ⟨q, hq⟩ := he_dvd
      refine ⟨q, ?_⟩
      have h1 := Nat.mul_div_cancel' hd_dvd
      calc n = d * (n / d) := h1.symm
        _ = d * (e * q) := by rw [hq]
        _ = d * e * q := by ring
    have hde0 : d * e ≠ 0 := by rintro h0; rw [h0] at hde_dvd; exact hn0 (zero_dvd_iff.mp hde_dvd)
    refine ⟨⟨⟨hde_dvd, hn0⟩, Nat.mul_le_mul hdU heV⟩,
      ⟨dvd_mul_right d e, hde0⟩, hdU, by rwa [Nat.mul_div_cancel_left e (by omega)]⟩
  · intro q hq
    rcases q with ⟨m, d⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨⟨hm_dvd, _⟩, _⟩, ⟨⟨hd_dvd_m, hm0⟩, hdU, hmdV⟩⟩
    have hd_dvd_n : d ∣ n := dvd_trans hd_dvd_m hm_dvd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd_m; exact hm0 hd_dvd_m
    have hnd0 : n / d ≠ 0 := by
      intro h0; have := Nat.mul_div_cancel' hd_dvd_n; rw [h0, mul_zero] at this; exact hn0 this.symm
    have hmd_dvd_nd : m / d ∣ n / d := by
      obtain ⟨q, hq⟩ := hm_dvd
      refine ⟨q, ?_⟩
      have h1 := Nat.mul_div_cancel' hd_dvd_n
      have h2 := Nat.mul_div_cancel' hd_dvd_m
      have h3 : d * (n / d) = d * ((m / d) * q) := by
        calc d * (n / d) = n := h1
          _ = m * q := hq
          _ = (d * (m / d)) * q := by rw [h2]
          _ = d * ((m / d) * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h3
    exact ⟨⟨⟨hd_dvd_n, hn0⟩, hdU⟩, ⟨⟨hmd_dvd_nd, hnd0⟩, hmdV⟩⟩
  · intro p hp
    rcases p with ⟨d, e⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1.1 (Nat.pos_of_ne_zero hn0)
    ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left e hdpos)
  · intro q hq
    rcases q with ⟨m, d⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq
    ext
    · exact Nat.mul_div_cancel' hq.2.1.1
    · rfl
  · intro p hp
    rcases p with ⟨d, e⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1.1 (Nat.pos_of_ne_zero hn0)
    rw [Nat.mul_div_cancel_left e hdpos]

private lemma vaughan_term2_swap (a a' U V : ℕ) (ha : 1 ≤ a) (F : ℕ → ℂ) :
    ∑ n ∈ Ico a a',
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e : ℝ) : ℂ) * F n =
      ∑ m ∈ Ico 1 (U * V + 1),
        ((∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) *
        ∑ k ∈ Ico ((a + m - 1) / m) ((a' + m - 1) / m), F (m * k) := by
  have h1 :
      ∑ n ∈ Ico a a',
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e : ℝ) : ℂ) * F n =
      ∑ n ∈ Ico a a',
        ((∑ m ∈ n.divisors.filter (· ≤ U * V),
            ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) * F n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
    rw [vaughan_term2_group n U V hn0]
  rw [h1]
  let c : ℕ → ℂ := fun m =>
    ((∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ)
  have hLHS : ∑ n ∈ Ico a a',
      ((∑ m ∈ n.divisors.filter (· ≤ U * V),
          ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) * F n =
      ∑ n ∈ Ico a a', ∑ m ∈ n.divisors.filter (· ≤ U * V), c m * F n := by
    apply Finset.sum_congr rfl; intro n _
    rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [hLHS]
  change ∑ n ∈ Ico a a', ∑ m ∈ n.divisors.filter (· ≤ U * V), c m * F n =
    ∑ m ∈ Ico 1 (U * V + 1), c m * ∑ k ∈ Ico ((a + m - 1) / m) ((a' + m - 1) / m), F (m * k)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨han, hna'⟩, ⟨hm_dvd, hn0⟩, hmUV⟩
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
    refine ⟨⟨hm1, by omega⟩, (ceil_div_le_iff' hm1).mpr (by omega), (lt_ceil_div_iff' hm1).mpr (by omega)⟩
  · intro q hq
    rcases q with ⟨m, k⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hm1, hmUV⟩, hklo, hkhi⟩
    have hlo : a ≤ m * k := (ceil_div_le_iff' hm1).mp hklo
    have hhi : m * k < a' := (lt_ceil_div_iff' hm1).mp hkhi
    refine ⟨⟨hlo, hhi⟩, ⟨dvd_mul_right m k, by omega⟩, by omega⟩
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    ext
    · exact Nat.mul_div_cancel' hp.2.1.1
    · rfl
  · intro q hq
    rcases q with ⟨m, k⟩
    simp only [mem_sigma, mem_Ico] at hq
    ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left k (by omega : 0 < m))
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.1]

private lemma vaughan_term3_swap (a a' U V : ℕ) (ha : 1 ≤ a) (F : ℕ → ℂ) :
    ∑ n ∈ Ico a a',
        ((∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) : ℝ) : ℂ) * F n =
      ∑ m ∈ Ico (U + 1) (a' / (V + 1) + 1),
        ((∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Ico (max (V + 1) ((a + m - 1) / m)) ((a' + m - 1) / m), ((Λ k : ℝ) : ℂ) * F (m * k) := by
  let b : ℕ → ℂ := fun m => ((∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ) : ℝ) : ℂ)
  have hLHS : ∑ n ∈ Ico a a',
      ((∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) : ℝ) : ℂ) * F n =
      ∑ n ∈ Ico a a', ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        b m * (((Λ (n / m) : ℝ) : ℂ) * F n) := by
    apply Finset.sum_congr rfl; intro n _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [Complex.ofReal_mul, mul_assoc]
  rw [hLHS]
  change ∑ n ∈ Ico a a', ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
      b m * (((Λ (n / m) : ℝ) : ℂ) * F n) =
    ∑ m ∈ Ico (U + 1) (a' / (V + 1) + 1), b m *
      ∑ k ∈ Ico (max (V + 1) ((a + m - 1) / m)) ((a' + m - 1) / m), ((Λ k : ℝ) : ℂ) * F (m * k)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors, max_le_iff] at hp ⊢
    rcases hp with ⟨⟨han, hna'⟩, ⟨hm_dvd, hn0⟩, hmU, hnmV⟩
    have hm1 : 1 ≤ m := by omega
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
    have hm_ub : m ≤ a' / (V + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < V + 1)]
      have h1 : m * (V + 1) ≤ m * (n / m) := Nat.mul_le_mul_left m hnmV
      omega
    refine ⟨⟨by omega, by omega⟩, ⟨hnmV, (ceil_div_le_iff' hm1).mpr (by omega)⟩,
      (lt_ceil_div_iff' hm1).mpr (by omega)⟩
  · intro q hq
    rcases q with ⟨m, k⟩
    simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors, max_le_iff] at hq ⊢
    rcases hq with ⟨⟨hmU, _⟩, ⟨hkV, hklo⟩, hkhi⟩
    have hm1 : 1 ≤ m := by omega
    have hlo : a ≤ m * k := (ceil_div_le_iff' hm1).mp hklo
    have hhi : m * k < a' := (lt_ceil_div_iff' hm1).mp hkhi
    refine ⟨⟨hlo, hhi⟩, ⟨dvd_mul_right m k, by omega⟩, by omega, by rwa [Nat.mul_div_cancel_left k (by omega)]⟩
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    ext
    · exact Nat.mul_div_cancel' hp.2.1.1
    · rfl
  · intro q hq
    rcases q with ⟨m, k⟩
    simp only [mem_sigma, mem_Ico] at hq
    ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left k (by omega : 0 < m))
  · intro p hp
    rcases p with ⟨n, m⟩
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.1]

/-- **Exact Bilinear Vaughan Assembly on `[a, a')`**:
For any `1 ≤ U`, `V < a`, and any `F : ℕ → ℂ`, `∑_{n ∈ [a, a')} Λ(n) F(n)` decomposes
identically into three shift-free bilinear sums over `F(m * k)`:
- Term 1 (Type I log): `1 ≤ d ≤ U`, `a ≤ d * k < a'`, weight `μ(d) log k`;
- Term 2 (Type I): `1 ≤ m ≤ U * V`, `a ≤ m * k < a'`, weight `∑_{d|m, d≤U, m/d≤V} μ(d) Λ(m/d)`;
- Term 3 (Type II): `U < m ≤ a' / (V + 1)`, `k > V`, `a ≤ m * k < a'`, weight `(∑_{d|m, d≤U} μ(d)) Λ(k)`.

Every dyadic box `[M, 2M) × [L, 2L)` inside Terms 1–3 then feeds directly into
`typeI_single_shell_bound` and `typeII_cauchy_schwarz_single_shell` in ONE shift-free
extended radix shell `[b^(ν - 1), 2 b^ν)` for EVERY base `b ≥ 2`. -/
theorem vaughan_bilinear_decomposition_Ico (a a' U V : ℕ) (hU : 1 ≤ U) (hVa : V < a)
    (F : ℕ → ℂ) :
    ∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * F n =
      (∑ d ∈ Ico 1 (U + 1), ((μ d : ℝ) : ℂ) *
        ∑ k ∈ Ico ((a + d - 1) / d) ((a' + d - 1) / d), ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k))
      - (∑ m ∈ Ico 1 (U * V + 1),
          ((∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) *
          ∑ k ∈ Ico ((a + m - 1) / m) ((a' + m - 1) / m), F (m * k))
      - (∑ m ∈ Ico (U + 1) (a' / (V + 1) + 1),
          ((∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Ico (max (V + 1) ((a + m - 1) / m)) ((a' + m - 1) / m), ((Λ k : ℝ) : ℂ) * F (m * k)) := by
  have ha1 : 1 ≤ a := by omega
  have hpt :
      ∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * F n =
        (∑ n ∈ Ico a a', ((∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * F n)
        - (∑ n ∈ Ico a a', ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e : ℝ) : ℂ) * F n)
        - (∑ n ∈ Ico a a', ((∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) : ℝ) : ℂ) * F n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hVn : V < n := lt_of_lt_of_le hVa (mem_Ico.mp hn).1
    have hv := congrArg (fun x : ℝ => (x : ℂ) * F n) (vaughan_identity n U V hU hVn)
    simpa only [Complex.ofReal_sub, sub_mul] using hv
  rw [hpt, vaughan_term1_swap a a' U hU ha1 F, vaughan_term2_swap a a' U V ha1 F,
      vaughan_term3_swap a a' U V ha1 F]

/-! ### 7. Complete `H4.Spec.gelfond` (Integers ∧ Primes) for Every Base `b ≥ 2` -/

/-- Frozen `H4.Spec.integers` statement (`2 ≤ P.natDegree`, all `b ≥ 2`). -/
def IntegersSpec : Prop :=
  ∀ (b : ℕ) (_hb : 2 ≤ b) (P : ℤ[X]) (_hd : 2 ≤ P.natDegree)
    (_hlead : 0 < P.leadingCoeff) (γ : ℝ) (_hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)

/-- **Complete `H4.Spec.gelfond` Theorem (`gelfond_complete_all_bases`)**:
Simultaneous Gelfond equidistribution modulo `m` (`Nat.Coprime m (b - 1)`) for BOTH
integers and primes along `s_b(P(·))`, for EVERY base `b ≥ 2` and EVERY `P : ℤ[X]` with
`2 ≤ P.natDegree` and `0 < P.leadingCoeff`, deduced unconditionally from `IntegersSpec`
and `PrimesSpecVonMangoldt`. -/
theorem gelfond_complete_all_bases (hInt : IntegersSpec) (hPrimes : PrimesSpecVonMangoldt)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    (Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (1 / (m : ℝ))))
    ∧
    (Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun p : ℕ => p.Prime ∧ sb b (P.eval (p : ℤ)) % m = r % m)).card : ℝ) /
          (((range N).filter Nat.Prime).card : ℝ)))
      Filter.atTop (nhds (1 / (m : ℝ)))) := by
  refine ⟨?_, gelfond_primes_all_bases hPrimes b hb P hd hlead m hm hcop r⟩
  -- Integer half by finite Fourier inversion + dyadic summation
  have hfreq : ∀ j ∈ Ico 1 m,
      Filter.Tendsto (fun N : ℕ =>
        ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ / (N : ℝ))
      Filter.atTop (nhds 0) := by
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjm⟩
    have hγ := coprime_nonint_freq hb hcop hj1 hjm
    obtain ⟨c, hc_pos, C, N₀, hbound⟩ := hInt b hb P hd hlead ((j : ℝ) / (m : ℝ)) hγ 0
    let c' : ℝ := min c (1 / 2)
    have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
    have hc'_le : c' ≤ 1 / 2 := min_le_right _ _
    let C₁ : ℝ := max C 0
    let M₀ : ℕ := max N₀ 1
    let f : ℕ → ℂ := fun n => e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))
    have hdyad : ∀ M : ℕ, M₀ ≤ M → ∀ a' : ℕ, M ≤ a' → a' ≤ 2 * M →
        ‖∑ n ∈ Ico M a', f n‖ ≤ C₁ * (M : ℝ) ^ (1 - c') := by
      intro M hM a' _ ha2
      have hbM := hbound M (le_trans (le_max_left _ _) hM) M a' (le_refl M) ha2 0 (by simp)
      simp only [Polynomial.eval_zero, add_zero] at hbM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hM)
      have hpow : (M : ℝ) ^ (1 - c) ≤ (M : ℝ) ^ (1 - c') :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [min_le_left c (1 / 2)])
      calc ‖∑ n ∈ Ico M a', f n‖ ≤ C * (M : ℝ) ^ (1 - c) := hbM
        _ ≤ C₁ * (M : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
        _ ≤ C₁ * (M : ℝ) ^ (1 - c') := mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
    obtain ⟨K, hK_nn, hK⟩ := sum_range_of_dyadic_bound' f (fun _ => le_of_eq (norm_e _))
      c' C₁ hc'_pos hc'_le (le_max_right C 0) M₀ (le_max_right _ _) hdyad
    refine squeeze_zero_norm'
      (a := fun N : ℕ => (M₀ : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) + K * (N : ℝ) ^ (-c')) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop M₀] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M₀) hN)
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hN_pos))]
      have hdiv := div_le_div_of_nonneg_right (hK N hN) (le_of_lt hN_pos)
      have h1 : (M₀ : ℝ) / (N : ℝ) = (M₀ : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      have h2 : K * (N : ℝ) ^ (1 - c') / (N : ℝ) = K * (N : ℝ) ^ (-c') := by
        calc K * (N : ℝ) ^ (1 - c') / (N : ℝ)
            = K * ((N : ℝ) ^ (1 - c') / (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]
          _ = K * (N : ℝ) ^ (1 - c' - 1) := by rw [← Real.rpow_sub hN_pos]
          _ = K * (N : ℝ) ^ (-c') := by congr 2; ring
      rw [add_div, h1, h2] at hdiv
      exact hdiv
    · have ht1 : Filter.Tendsto (fun N : ℕ => (M₀ : ℝ) * (N : ℝ) ^ (-(1 : ℝ)))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
        simpa using h.const_mul (M₀ : ℝ)
      have ht2 : Filter.Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-c'))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop hc'_pos).comp tendsto_natCast_atTop_atTop
        simpa using h.const_mul K
      simpa using ht1.add ht2
  have hsum_tendsto : Filter.Tendsto (fun N : ℕ =>
      (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
        ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finset_sum_zero' (Ico 1 m) _ hfreq
    simpa using hsum.const_mul (1 / (m : ℝ))
  rw [Metric.tendsto_atTop] at hsum_tendsto ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsum_tendsto ε hε
  refine ⟨max N₁ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hN_pos)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
  let S_N : ℂ := ∑ j ∈ Ico 1 m,
    e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
      ∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))
  have hf_diff :
      (((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) /
        (N : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ) =
      ((m : ℂ) * (N : ℂ))⁻¹ * S_N := by
    have hcard :
        ((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℂ)) =
        ∑ n ∈ range N, (if sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℂ) else 0) := by
      simp [Finset.sum_boole]
    have hfour :
        ∑ n ∈ range N, (if sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℂ) else 0) =
        ((m : ℂ)⁻¹) * ∑ j ∈ range m,
          e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
            ∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ)) := by
      simp_rw [finite_fourier_mod m hm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← e_add]; congr 1; ring
    have hsplit0 : ∑ j ∈ range m,
          e (-(((j : ℝ) / (m : ℝ)) * (r : ℝ))) *
            ∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ)) =
        (N : ℂ) + S_N := by
      rw [← Nat.Ico_zero_eq_range, sum_Ico_split_mid' _ 0 m 1, min_eq_right hm, max_eq_right (Nat.zero_le 1)]
      congr 1
      have h0 : Ico 0 1 = {0} := by decide
      rw [h0, sum_singleton]; simp [e]
    calc (((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) /
            (N : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ)
        = ((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℂ)) /
            (N : ℂ) - 1 / (m : ℂ) := by push_cast; rfl
      _ = ((m : ℂ)⁻¹ * ((N : ℂ) + S_N)) / (N : ℂ) - 1 / (m : ℂ) := by
            rw [hcard, hfour, hsplit0]
      _ = ((m : ℂ) * (N : ℂ))⁻¹ * S_N := by
            field_simp [hm_ne, hN_ne]; ring
  rw [Real.dist_eq]
  have hnorm_eq :
      |((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) /
        (N : ℝ)) - (1 / (m : ℝ))| =
      ‖(((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) /
        (N : ℝ) - (1 / (m : ℝ)) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hf_diff, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hle : ((m : ℝ) * (N : ℝ))⁻¹ * ‖S_N‖ ≤
      (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
        ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ / (N : ℝ) := by
    have h1 : ‖S_N‖ ≤
        ∑ j ∈ Ico 1 m, ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_e, one_mul]
    calc ((m : ℝ) * (N : ℝ))⁻¹ * ‖S_N‖
        ≤ ((m : ℝ) * (N : ℝ))⁻¹ *
          ∑ j ∈ Ico 1 m, ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (m : ℝ)) * ∑ j ∈ Ico 1 m,
          ‖∑ n ∈ range N, e (((j : ℝ) / (m : ℝ)) * (sb b (P.eval (n : ℤ)) : ℝ))‖ / (N : ℝ) := by
          rw [← Finset.sum_div]; field_simp [ne_of_gt hm_pos, ne_of_gt hN_pos]
  have hlt := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun j _ => div_nonneg (norm_nonneg _) (le_of_lt hN_pos)))] at hlt
  exact lt_of_le_of_lt hle hlt

#print axioms vaughan_identity
#print axioms vaughan_bilinear_decomposition_Ico
#print axioms typeI_single_shell_bound
#print axioms typeII_cauchy_schwarz_single_shell
#print axioms chebyshev_pi_lower_bound
#print axioms vonMangoldt_strip_prime_powers
#print axioms abel_remove_log_dyadic
#print axioms gelfond_primes_all_bases
#print axioms gelfond_complete_all_bases

end H4P.HL.C2.harvest.PRAssembly
