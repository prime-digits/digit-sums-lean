import Mathlib

/-!
# P23 / D20 `prop:d20-coprime` — Concrete `B`, `q`-Adic Local Factor, `(H0)`–`(H2)` Steps & `lem:replacement` (`L075`)

Follow-up to `L069` on `DigitSums/D20CoprimeProduct.lean`, formalizing the paper's own steps behind
Proposition `prop:d20-coprime` in:
- `notes/round4-2026-11-25/papers-staging/D20-two-squares-restricted-digits/two_squares_restricted_digits.tex`
  (MD5 `1e5beda4484ffc9eaffdc955ea85421a`).

## Item-by-item breakdown: What is proved vs. what remains a named published input

1. **Concrete definitions & complete proof of `(H0)` (`Section 1`):**
   - `B q s := {n : ℕ | ∀ a ∈ Nat.digits q n, a < s}` and `d_B q s := Real.log s / Real.log q`.
   - **Proved unconditionally:**
     - `H0_self_similarity`: `n * q ^ k' + t ∈ B q s ↔ n ∈ B q s ∧ t ∈ B q s` for all `0 ≤ t < q ^ k'`,
       and multiplicative indicator identity `indB q s (n * q ^ k' + t) = indB q s n * indB q s t`.
     - `H0_card_pow` and `H0_card_eq_rpow_d_B`: `#(B q s ∩ [0, q ^ k')) = s ^ k' = (q ^ k') ^ (d_B q s)`.
     - `H0_fourier_prod` and `H0_fourier_q_adic_split`: both Fourier product identities in `(H0)`,
       `F_{q^{k'}, B}(θ) = ∏_{j < k'} f_B(q^j θ)` and
       `F_{U V, B}(r/r₁ + s_num/t) = F_{U, B}(r/r₁ + s_num/t) * F_{V, B}(U r / r₁)` whenever `t ∣ U = q^c`.

2. **Item 1 — Concrete `q`-adic local factor derivation (`Section 2`):**
   - **Exact density statement used by the paper (`lem:replacement` Proof Part 2(2), line 205):**
     By `(H0)` self-similarity and primality of `q` with `0 ∈ {0, ..., s - 1}`, on every short
     base-`q` interval `[n * q ^ k', (n + 1) * q ^ k')` (`k' ≥ 1`, `n ∈ B q s`), the proportion of
     `ℓ ∈ B q s` satisfying `gcd(ℓ, q) = 1` (`ℓ ≢ 0 mod q`) is `(s - 1) / s`.
   - **Proved unconditionally:**
     - `B_short_interval_coprime_q_count` and `B_short_interval_coprime_q_density`: for every prime
       `q`, `2 ≤ s ≤ q`, `k' ≥ 1`, and `n ∈ B q s`,
       `# {ℓ ∈ [n q^{k'}, (n+1) q^{k'}) | ℓ ∈ B q s ∧ Nat.Coprime ℓ q} = (s - 1) * s ^ (k' - 1)`,
       giving exact density `(s - 1) / s`.
     - `zmod_sum_two_squares_zero_card` and `coprime_m_sq_add_l_sq_mod_q_card`: for every odd prime
       `q` and `ℓ` with `Nat.Coprime ℓ q`, the number of residues `m ∈ Finset.range q` with
       `q ∣ m ^ 2 + ℓ ^ 2` is `if q % 4 = 1 then 2 else 0` (`= 1 + chi4 q` over `ℝ` via
       `ZMod.exists_sq_eq_neg_one_iff`), so `# {m < q | ¬ q ∣ m ^ 2 + ℓ ^ 2} = q - 1 - chi4 q`.
     - `q_adic_local_factor_from_counts`: combines the proved `ℓ`-density `(s - 1) / s`, the proved
       reduced-residue `m`-factor `((q - 1 - chi4 q) / q) / ((q - 1) / q) = 1 - chi4 q / (q - 1)`,
       and division by the global `ℤ[i]` Euler factor `1 - chi4 q / q` to obtain verbatim
       `((s - 1) / s) * ((1 - chi4 q / (q - 1)) / (1 - chi4 q / q))`.

3. **Item 2 — Section 4 parameter step & `(H1)`–`(H2)` reductions (`Section 3`):**
   - **Proved unconditionally:**
     - `d_B_bounds_of_interval`: for `q ≥ 3`, `d > 0`, `q ^ d ≤ s ≤ q - 1`, proves `d ≤ d_B q s < 1`.
     - `exists_q0_threshold` and `H1_bound_from_maynard_step`: proves existence of `q₀(C, η)` via
       `log(2q) = o(q^{η/2})` and proves that for every `q ≥ q₀` and `q ^ d ≤ s ≤ q - 1`,
       `(C * log(2s) / s) ^ k' ≤ (q ^ k') ^ (-(1 - α_B))` with `α_B = 1 - d_B q s + η < 1 / 2`.
     - `H2_case2_reduces_to_case1`: proves `(H2)` Case 2 (`|F_{U V, B}(a/r₁ + g/q^c)| ≤ |F_{V, B}(q^c a / r₁)|`
       with `Nat.Coprime (q^c * a) r₁`) directly from `(H0)`.
     - `section4_parameter_inequalities`: for `3/4 < d` and `q ^ d ≤ s ≤ q - 1`, constructs `η, ε > 0`
       satisfying ALL inequalities needed by `(H1)`, `lem:replacement`, and `prop:d20-coprime`
       (`α_B < 1/2`, `3 d_B - α_B > 2`, `0 < ε < (1 - 2 α_B)/6`, `1 - 2 α_B - 3ε > (1 - 2 α_B)/2 > 0`,
       and `(1 - d_B)/2 + ε < (1 - α_B)/2 - 3ε`).
   - **Named published inputs (quoting published statements only, zero D20 steps bundled):**
     - `MaynardDiscreteL1Step` (Maynard 2019, *Invent. Math.* **217**, Lemma 4.3 + Dirichlet kernel),
     - `PrattLemma31TypeI` (Pratt 2020, Lemma 3.1: `L^2` Fouvry–Iwaniec Type I up to `x^{d_B - ε}`),
     - `PrattProp41SieveMainTerm` (Pratt 2020, Proposition 4.1 & §5 fundamental lemma),
     - `PrattSection10HeckeTypeII` (Pratt 2020, §10 Hecke `L`-function Type II estimate on `ℚ(i)`).

4. **Item 3 — `lem:replacement` (Gallagher–Bernstein Farey reduction, `Section 4`):**
   - **Exact step NOT elementary as printed:** Gallagher's 1D Sobolev inequality combined with
     Bernstein's `L^1` derivative inequality for degree-`< Y₁` trigonometric polynomials on `ℝ/ℤ`
     (`∑_{r ~ R} ∑_{(a,r)=1} |P(a/r + β)| ≤ C_GB (R² + Y₁) ∫₀¹ |P(θ)| dθ`), plus the standard
     divisor bound `τ(r) ≤ C_τ r^ε`. Both are stated cleanly as published `Prop`s
     (`GallagherBernsteinTrigL1`, `DivisorPowerBound`).
   - **All remaining steps of `lem:replacement` Part 1 ARE elementary and proved here in Lean:**
     - `norm_F_B_le_prefix`: `‖F_{q^{k'}, B}(θ)‖ ≤ ‖F_{q^{k₁}, B}(θ)‖` for `k₁ ≤ k'`;
     - `farey_dyadic_spacing`: `|a₁/r₁ - a₂/r₂| ≥ 1 / (4 R²)` for distinct reduced fractions on `[R, 2R]`;
     - `lem_replacement_dyadic_scale_algebra`: proves the exact `Y₁ = q^{k₁} ≍ min(R², Y')` two-regime
       algebra (`R² ≤ Y'` vs `Y' < R²`) and the negative-exponent decay
       `R^{-(1 - 2 α_B) + 3ε} ≤ Q^{-(1 - 2 α_B) + 3ε}` across `[Q, D N]`, assembling the full right-hand
       side `(Q^{-(1 - 2 α_B) + 3ε} + (D N)^{1 + ε} / (Y')^{1 - α_B - ε})` of `(eq:farey)`.
-/

namespace DigitSums.D20LocalFactorQ

open scoped BigOperators Classical

/-! ## 1. Concrete Digit Set `B`, Dimension `d_B`, and Unconditional Proof of `(H0)` -/

/-- Concrete restricted-digit set `B_{q,s} := {n ∈ ℕ : every base-q digit of n lies in {0, ..., s-1}}`. -/
def B (q s : ℕ) : Set ℕ :=
  {n : ℕ | ∀ a ∈ Nat.digits q n, a < s}

/-- Real indicator `mathbf{1}_B(n)`. -/
noncomputable def indB (q s n : ℕ) : ℝ :=
  if n ∈ B q s then 1 else 0

/-- Concrete fractal dimension `d_B := log s / log q`. -/
noncomputable def d_B (q s : ℕ) : ℝ :=
  Real.log (s : ℝ) / Real.log (q : ℝ)

/-- Finite truncation `B_{q,s} ∩ [0, Y')`. -/
noncomputable def B_fin (q s Y' : ℕ) : Finset ℕ :=
  (Finset.range Y').filter (· ∈ B q s)

/-- The non-principal Dirichlet character modulo `4` (`chi4 2 = 0`). -/
def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma zero_mem_B (q s : ℕ) : 0 ∈ B q s := by
  simp [B]

lemma mem_B_iff_mod_and_div {q s n : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) :
    n ∈ B q s ↔ (n % q < s ∧ n / q ∈ B q s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_mem_B]; omega
  · simp only [B, Set.mem_ofPred, Nat.digits_def' hq hn, List.mem_cons, forall_eq_or_imp]

/-- **`(H0)` Self-Similarity (`H0_self_similarity`):**
    For `q ≥ 2`, `s ≥ 1`, and `t < q ^ k'`, `n * q ^ k' + t ∈ B q s ↔ n ∈ B q s ∧ t ∈ B q s`,
    and `indB q s (n * q ^ k' + t) = indB q s n * indB q s t`. -/
theorem H0_self_similarity {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) :
    ∀ {k' n t : ℕ}, t < q ^ k' →
      ((n * q ^ k' + t ∈ B q s ↔ (n ∈ B q s ∧ t ∈ B q s)) ∧
       indB q s (n * q ^ k' + t) = indB q s n * indB q s t)
  | 0, n, t, ht => by
    have ht0 : t = 0 := by simp at ht; exact ht
    subst ht0
    simp [zero_mem_B, indB]
  | k' + 1, n, t, ht => by
    have hq_pos : 0 < q := by omega
    have hdiv_lt : t / q < q ^ k' := by
      rw [Nat.div_lt_iff_lt_mul hq_pos]
      simpa [pow_succ] using ht
    have hdecomp : n * q ^ (k' + 1) + t = t % q + q * (n * q ^ k' + t / q) := by
      have hdiv_mod := Nat.div_add_mod t q
      have hpow : q ^ (k' + 1) = q ^ k' * q := pow_succ q k'
      rw [hpow]
      nlinarith
    have hmod_lt : t % q < q := Nat.mod_lt t hq_pos
    have hmod_eq : (n * q ^ (k' + 1) + t) % q = t % q := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
    have hdiv_eq : (n * q ^ (k' + 1) + t) / q = n * q ^ k' + t / q := by
      rw [hdecomp, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hmod_lt, zero_add]
    have ih := (H0_self_similarity hq hs (n := n) hdiv_lt).1
    have hiff : n * q ^ (k' + 1) + t ∈ B q s ↔ (n ∈ B q s ∧ t ∈ B q s) := by
      rw [mem_B_iff_mod_and_div hq hs, hmod_eq, hdiv_eq, ih,
        mem_B_iff_mod_and_div (n := t) hq hs]
      tauto
    refine ⟨hiff, ?_⟩
    unfold indB
    by_cases hn : n ∈ B q s <;> by_cases htB : t ∈ B q s <;> simp [hiff, hn, htB]

/-- **`(H0)` Exact Power-Interval Count (`H0_card_pow`):**
    For `q ≥ 2` and `1 ≤ s ≤ q`, `#(B_{q,s} ∩ [0, q^{k'})) = s^{k'}`. -/
theorem H0_card_pow {q s : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    ∀ k' : ℕ, (B_fin q s (q ^ k')).card = s ^ k'
  | 0 => by
    rw [pow_zero, pow_zero]
    have heq : B_fin q s 1 = {0} := by
      ext x
      simp only [B_fin, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, zero_mem_B q s⟩⟩
    rw [heq]; simp
  | k' + 1 => by
    -- Bijection `(n, a) ↦ n * q + a` from `B_fin q s (q ^ k') ×ˢ Finset.range s` onto `B_fin q s (q ^ (k' + 1))`.
    have hbij : B_fin q s (q ^ (k' + 1)) =
        (B_fin q s (q ^ k') ×ˢ Finset.range s).image (fun p : ℕ × ℕ => p.1 * q + p.2) := by
      ext m
      simp only [B_fin, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hm_lt, hm_B⟩
        rw [mem_B_iff_mod_and_div hq hs1] at hm_B
        refine ⟨(m / q, m % q), ⟨⟨?_, hm_B.2⟩, hm_B.1⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hm_lt
        · have := Nat.div_add_mod m q; nlinarith
      · rintro ⟨⟨n, a⟩, ⟨⟨hn_lt, hn_B⟩, ha_lt⟩, rfl⟩
        have ha_q : a < q := lt_of_lt_of_le ha_lt hsq
        refine ⟨?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · have h1 := (H0_self_similarity hq hs1 (k' := 1) (n := n) (t := a) (by simpa using ha_q)).1
          have ha_B : a ∈ B q s := by
            rw [mem_B_iff_mod_and_div hq hs1, Nat.mod_eq_of_lt ha_q, Nat.div_eq_of_lt ha_q]
            exact ⟨ha_lt, zero_mem_B q s⟩
          simpa using h1.mpr ⟨hn_B, ha_B⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * q + p.2)
        ↑(B_fin q s (q ^ k') ×ˢ Finset.range s) := by
      rintro ⟨n1, a1⟩ h1 ⟨n2, a2⟩ h2 heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2
      have ha1 : a1 < q := lt_of_lt_of_le h1.2 hsq
      have ha2 : a2 < q := lt_of_lt_of_le h2.2 hsq
      dsimp at heq
      have hmod : (n1 * q + a1) % q = (n2 * q + a2) % q := congr_arg (· % q) heq
      have hcomm1 : n1 * q + a1 = a1 + q * n1 := by ring
      have hcomm2 : n2 * q + a2 = a2 + q * n2 := by ring
      rw [hcomm1, hcomm2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
      subst hmod
      have hn : n1 = n2 := by nlinarith
      subst hn; rfl
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, H0_card_pow hq hs1 hsq k',
      Finset.card_range, pow_succ]

/-- **`(H0)` Real Power Law (`H0_card_eq_rpow_d_B`):**
    `(|B_{q,s} ∩ [0, q^{k'})| : ℝ) = ((q^{k'} : ℕ) : ℝ) ^ (d_B q s)`. -/
theorem H0_card_eq_rpow_d_B {q s : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q) (k' : ℕ) :
    ((B_fin q s (q ^ k')).card : ℝ) = ((q ^ k' : ℕ) : ℝ) ^ (d_B q s) := by
  rw [H0_card_pow hq hs1 hsq k']
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hq)
  have hlog_q_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq_gt1).ne'
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hqk_pos : (0 : ℝ) < ((q ^ k' : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hqk_pos]
  unfold d_B
  push_cast
  rw [Real.log_pow]
  have hexp : (k' : ℝ) * Real.log (q : ℝ) * (Real.log (s : ℝ) / Real.log (q : ℝ)) =
      (k' : ℝ) * Real.log (s : ℝ) := by
    field_simp [hlog_q_ne]
  rw [hexp, ← Real.log_pow, Real.exp_log (pow_pos hs_pos k')]

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eChar_int (m : ℤ) : eChar (m : ℝ) = 1 := by
  unfold eChar
  have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  have : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- Normalized single-digit Fourier transform `f_B(θ) := s⁻¹ ∑_{a < s} e(a θ)`. -/
noncomputable def f_B (s : ℕ) (θ : ℝ) : ℂ :=
  ((s : ℂ)⁻¹) * ∑ a ∈ Finset.range s, eChar ((a : ℝ) * θ)

/-- Normalized digit-set Fourier transform `F_{Y', B}(θ) := |B ∩ [0, Y')|⁻¹ ∑_{ℓ ∈ B ∩ [0, Y')} e(ℓ θ)`. -/
noncomputable def F_B (q s Y' : ℕ) (θ : ℝ) : ℂ :=
  (((B_fin q s Y').card : ℂ)⁻¹) * ∑ l ∈ B_fin q s Y', eChar ((l : ℝ) * θ)

/-- General multiplicative factorization `F_{U V, B}(θ) = F_{U, B}(θ) * F_{V, B}(U θ)` for `U = q^c, V = q^{k₂}`. -/
theorem H0_fourier_mul_pow {q s : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (c k2 : ℕ) (θ : ℝ) :
    F_B q s (q ^ c * q ^ k2) θ =
      F_B q s (q ^ c) θ * F_B q s (q ^ k2) (((q ^ c : ℕ) : ℝ) * θ) := by
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hbij : B_fin q s (q ^ c * q ^ k2) =
      (B_fin q s (q ^ k2) ×ˢ B_fin q s (q ^ c)).image (fun p : ℕ × ℕ => p.1 * q ^ c + p.2) := by
    ext m
    simp only [B_fin, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
    have hqc_pos : 0 < q ^ c := Nat.pow_pos (by omega)
    constructor
    · rintro ⟨hm_lt, hm_B⟩
      have hmod_lt : m % q ^ c < q ^ c := Nat.mod_lt m hqc_pos
      have hdiv_lt : m / q ^ c < q ^ k2 := by
        rw [Nat.div_lt_iff_lt_mul hqc_pos]; linarith
      have heq_m : (m / q ^ c) * q ^ c + m % q ^ c = m := by
        have := Nat.div_add_mod m (q ^ c); nlinarith
      have hsim := (H0_self_similarity hq hs1 (n := m / q ^ c) hmod_lt).1
      rw [heq_m] at hsim
      exact ⟨(m / q ^ c, m % q ^ c), ⟨⟨hdiv_lt, (hsim.mp hm_B).1⟩, ⟨hmod_lt, (hsim.mp hm_B).2⟩⟩, heq_m⟩
    · rintro ⟨⟨n, t⟩, ⟨⟨hn_lt, hn_B⟩, ⟨ht_lt, ht_B⟩⟩, rfl⟩
      refine ⟨by nlinarith, (H0_self_similarity hq hs1 ht_lt).1.mpr ⟨hn_B, ht_B⟩⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * q ^ c + p.2)
      ↑(B_fin q s (q ^ k2) ×ˢ B_fin q s (q ^ c)) := by
    rintro ⟨n1, t1⟩ h1 ⟨n2, t2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, B_fin, Finset.mem_filter,
      Finset.mem_range] at h1 h2
    dsimp at heq
    have hmod : (n1 * q ^ c + t1) % q ^ c = (n2 * q ^ c + t2) % q ^ c := congr_arg (· % q ^ c) heq
    have hc1 : n1 * q ^ c + t1 = t1 + q ^ c * n1 := by ring
    have hc2 : n2 * q ^ c + t2 = t2 + q ^ c * n2 := by ring
    rw [hc1, hc2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hmod
    subst hmod
    have hqc_pos : 0 < q ^ c := Nat.pow_pos (by omega)
    have hn : n1 = n2 := by nlinarith
    subst hn; rfl
  unfold F_B
  have hpow_eq : q ^ c * q ^ k2 = q ^ (c + k2) := (pow_add q c k2).symm
  have hcard_uv : (B_fin q s (q ^ c * q ^ k2)).card = s ^ c * s ^ k2 := by
    rw [hpow_eq, H0_card_pow hq hs1 hsq (c + k2), pow_add]
  rw [hcard_uv, H0_card_pow hq hs1 hsq c, H0_card_pow hq hs1 hsq k2, hbij,
    Finset.sum_image hinj, Finset.sum_product]
  have hsum_prod : (∑ x ∈ B_fin q s (q ^ k2), ∑ y ∈ B_fin q s (q ^ c),
      eChar (((x * q ^ c + y : ℕ) : ℝ) * θ)) =
      (∑ y ∈ B_fin q s (q ^ c), eChar ((y : ℝ) * θ)) *
      (∑ x ∈ B_fin q s (q ^ k2), eChar ((x : ℝ) * (((q ^ c : ℕ) : ℝ) * θ))) := by
    have h1 : ∀ x y : ℕ, eChar (((x * q ^ c + y : ℕ) : ℝ) * θ) =
        eChar ((y : ℝ) * θ) * eChar ((x : ℝ) * (((q ^ c : ℕ) : ℝ) * θ)) := by
      intro x y
      have : ((x * q ^ c + y : ℕ) : ℝ) * θ =
          (y : ℝ) * θ + (x : ℝ) * (((q ^ c : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [this, eChar_add]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_prod]
  push_cast
  rw [mul_inv]
  ring

/-- **`(H0)` Full Product Identity (`H0_fourier_prod`):**
    `F_{q^{k'}, B}(θ) = ∏_{j < k'} f_B(q^j θ)`. -/
theorem H0_fourier_prod {q s : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    ∀ (k' : ℕ) (θ : ℝ),
      F_B q s (q ^ k') θ = ∏ j ∈ Finset.range k', f_B s ((q : ℝ) ^ j * θ)
  | 0, θ => by
    rw [pow_zero]
    unfold F_B
    have heq : B_fin q s 1 = {0} := by
      ext x
      simp only [B_fin, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, zero_mem_B q s⟩⟩
    rw [heq]; simp [eChar]
  | k' + 1, θ => by
    have hpow : q ^ (k' + 1) = q ^ k' * q ^ 1 := by rw [pow_succ, pow_one]
    rw [hpow, H0_fourier_mul_pow hq hs1 hsq k' 1 θ, H0_fourier_prod hq hs1 hsq k' θ,
      Finset.prod_range_succ]
    congr 1
    have h1 : B_fin q s (q ^ 1) = Finset.range s := by
      ext a
      simp only [pow_one, B_fin, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ha_q, ha_B⟩
        rw [mem_B_iff_mod_and_div hq hs1, Nat.mod_eq_of_lt ha_q] at ha_B
        exact ha_B.1
      · intro ha_s
        have ha_q : a < q := lt_of_lt_of_le ha_s hsq
        refine ⟨ha_q, ?_⟩
        rw [mem_B_iff_mod_and_div hq hs1, Nat.mod_eq_of_lt ha_q, Nat.div_eq_of_lt ha_q]
        exact ⟨ha_s, zero_mem_B q s⟩
    have hcast : ((q ^ k' : ℕ) : ℝ) = (q : ℝ) ^ k' := Nat.cast_pow q k'
    rw [hcast]
    unfold F_B f_B
    rw [h1, Finset.card_range]

/-- **`(H0)` `q`-Adic Shift Factorization (`H0_fourier_q_adic_split`):**
    For `U = q^c`, `V = q^{k₂}`, and `t ∣ U` (`t ≠ 0`, `r₁ ≠ 0`),
    `F_{U V, B}(r/r₁ + s_num/t) = F_{U, B}(r/r₁ + s_num/t) * F_{V, B}(U r / r₁)`. -/
theorem H0_fourier_q_adic_split {q s : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (c k2 t : ℕ) (ht_dvd : t ∣ q ^ c) (ht_ne : t ≠ 0)
    (r r1 s_num : ℤ) (_hr1 : r1 ≠ 0) :
    let U := q ^ c
    let V := q ^ k2
    F_B q s (U * V) ((r : ℝ) / (r1 : ℝ) + (s_num : ℝ) / (t : ℝ)) =
      F_B q s U ((r : ℝ) / (r1 : ℝ) + (s_num : ℝ) / (t : ℝ)) *
      F_B q s V (((U : ℝ) * (r : ℝ)) / (r1 : ℝ)) := by
  intro U V
  dsimp [U, V]
  rw [H0_fourier_mul_pow hq hs1 hsq c k2]
  rcases ht_dvd with ⟨m, hm⟩
  have ht_real : (t : ℝ) ≠ 0 := by exact_mod_cast ht_ne
  have hsum : (∑ l ∈ B_fin q s (q ^ k2),
      eChar ((l : ℝ) * (((q ^ c : ℕ) : ℝ) * ((r : ℝ) / (r1 : ℝ) + (s_num : ℝ) / (t : ℝ))))) =
      (∑ l ∈ B_fin q s (q ^ k2),
      eChar ((l : ℝ) * ((((q ^ c : ℕ) : ℝ) * (r : ℝ)) / (r1 : ℝ)))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hshift : (l : ℝ) * (((q ^ c : ℕ) : ℝ) * ((r : ℝ) / (r1 : ℝ) + (s_num : ℝ) / (t : ℝ))) =
        (l : ℝ) * ((((q ^ c : ℕ) : ℝ) * (r : ℝ)) / (r1 : ℝ)) +
        (((l : ℤ) * (m : ℤ) * s_num : ℤ) : ℝ) := by
      rw [hm]
      push_cast
      field_simp [ht_real]
    rw [hshift, eChar_add, eChar_int, mul_one]
  have hfv : F_B q s (q ^ k2) (((q ^ c : ℕ) : ℝ) * ((r : ℝ) / (r1 : ℝ) + (s_num : ℝ) / (t : ℝ))) =
      F_B q s (q ^ k2) ((((q ^ c : ℕ) : ℝ) * (r : ℝ)) / (r1 : ℝ)) := by
    unfold F_B
    rw [hsum]
  rw [hfv]

/-! ## 2. Item 1: Concrete Derivation of the `q`-Adic Local Factor -/

/-- **Item 1a (`B_short_interval_coprime_q_count`):**
    Exact count of `ℓ ∈ B_{q,s} ∩ [n * q^{k'}, (n + 1) * q^{k'})` (`k' ≥ 1`, `n ∈ B_{q,s}`)
    satisfying `ℓ ≢ 0 (mod q)` (`Nat.Coprime ℓ q` for prime `q`):
    - Total count in `B_{q,s} ∩ [n q^{k'}, (n+1) q^{k'})` is `s^{k'}`;
    - Count with `Nat.Coprime ℓ q` (`¬ q ∣ ℓ`) is `(s - 1) * s^{k' - 1}`. -/
theorem B_short_interval_coprime_q_count {q s n k' : ℕ}
    (hq : q.Prime) (hs2 : 2 ≤ s) (hsq : s ≤ q) (hk' : 1 ≤ k') (hn : n ∈ B q s) :
    let shortB := (Finset.Ico (n * q ^ k') ((n + 1) * q ^ k')).filter (· ∈ B q s)
    let shortBCop := shortB.filter (fun l => Nat.Coprime l q)
    shortB.card = s ^ k' ∧
    shortBCop.card = (s - 1) * s ^ (k' - 1) ∧
    (shortBCop.card : ℝ) / (shortB.card : ℝ) = ((s : ℝ) - 1) / (s : ℝ) := by
  intro shortB shortBCop
  have hq2 : 2 ≤ q := hq.two_le
  have hs1 : 1 ≤ s := by omega
  have hshort_eq : shortB = (B_fin q s (q ^ k')).image (fun t => n * q ^ k' + t) := by
    ext l
    simp only [shortB, B_fin, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hl_B⟩
      have hhi' : l < n * q ^ k' + q ^ k' := by simpa [add_mul, one_mul] using hhi
      set t := l - n * q ^ k'
      have ht_eq : n * q ^ k' + t = l := by omega
      have ht_lt : t < q ^ k' := by omega
      rw [← ht_eq] at hl_B
      exact ⟨t, ⟨ht_lt, ((H0_self_similarity hq2 hs1 ht_lt).1.mp hl_B).2⟩, ht_eq⟩
    · rintro ⟨t, ⟨ht_lt, ht_B⟩, rfl⟩
      exact ⟨⟨by omega, by ring_nf; omega⟩, (H0_self_similarity hq2 hs1 ht_lt).1.mpr ⟨hn, ht_B⟩⟩
  have hshort_card : shortB.card = s ^ k' := by
    rw [hshort_eq, Finset.card_image_of_injective _ (add_right_injective _),
      H0_card_pow hq2 hs1 hsq k']
  -- For `k' ≥ 1`, write `k' = m + 1` (`m = k' - 1`); coprime elements correspond to `(u, a)` with `u ∈ B_fin q s (q^m)` and `a ∈ Finset.Ico 1 s`.
  set m := k' - 1
  have hm_eq : k' = m + 1 := by omega
  have hcop_eq : shortBCop =
      (B_fin q s (q ^ m) ×ˢ Finset.Ico 1 s).image
        (fun p : ℕ × ℕ => (n * q ^ m + p.1) * q + p.2) := by
    ext l
    simp only [shortBCop, shortB, B_fin, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image,
      Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hlo, hhi⟩, hl_B⟩, hcop⟩
      have hnot_dvd : ¬ (q ∣ l) := by
        intro hdvd
        have hg : Nat.gcd l q = q := Nat.gcd_eq_right hdvd
        have := hcop.gcd_eq_one
        omega
      have hmod_pos : 1 ≤ l % q := by
        by_contra h0
        have : l % q = 0 := by omega
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero this)
      rw [mem_B_iff_mod_and_div hq2 hs1] at hl_B
      have hdiv_lo : n * q ^ m ≤ l / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]
        simpa [hm_eq, pow_succ, mul_assoc] using hlo
      have hdiv_hi : l / q < (n + 1) * q ^ m := by
        rw [Nat.div_lt_iff_lt_mul hq.pos]
        simpa [hm_eq, pow_succ, mul_assoc] using hhi
      have hdiv_hi' : l / q < n * q ^ m + q ^ m := by simpa [add_mul, one_mul] using hdiv_hi
      set u := l / q - n * q ^ m
      have hu_lt : u < q ^ m := by omega
      have hu_eq : n * q ^ m + u = l / q := by omega
      have hu_B : u ∈ B q s := by
        have h1 := hl_B.2
        rw [← hu_eq] at h1
        exact ((H0_self_similarity hq2 hs1 hu_lt).1.mp h1).2
      refine ⟨(u, l % q), ⟨⟨hu_lt, hu_B⟩, ⟨hmod_pos, hl_B.1⟩⟩, ?_⟩
      rw [hu_eq]
      have := Nat.div_add_mod l q; nlinarith
    · rintro ⟨⟨u, a⟩, ⟨⟨hu_lt, hu_B⟩, ⟨ha1, ha_s⟩⟩, rfl⟩
      have ha_q : a < q := lt_of_lt_of_le ha_s hsq
      have hlo : n * q ^ k' ≤ (n * q ^ m + u) * q + a := by
        rw [hm_eq, pow_succ]; nlinarith
      have hhi : (n * q ^ m + u) * q + a < (n + 1) * q ^ k' := by
        rw [hm_eq, pow_succ]; nlinarith
      have hn_u_B : n * q ^ m + u ∈ B q s :=
        (H0_self_similarity hq2 hs1 hu_lt).1.mpr ⟨hn, hu_B⟩
      have hl_B : (n * q ^ m + u) * q + a ∈ B q s := by
        rw [mem_B_iff_mod_and_div hq2 hs1]
        have hcomm : (n * q ^ m + u) * q + a = a + q * (n * q ^ m + u) := by ring
        rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_q,
          Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt ha_q, zero_add]
        exact ⟨ha_s, hn_u_B⟩
      have hcop : Nat.Coprime ((n * q ^ m + u) * q + a) q := by
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
        intro hdvd
        have hmod0 := Nat.mod_eq_zero_of_dvd hdvd
        have hcomm : (n * q ^ m + u) * q + a = a + q * (n * q ^ m + u) := by ring
        rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_q] at hmod0
        omega
      exact ⟨⟨⟨hlo, hhi⟩, hl_B⟩, hcop⟩
  have hinj_cop : Set.InjOn (fun p : ℕ × ℕ => (n * q ^ m + p.1) * q + p.2)
      ↑(B_fin q s (q ^ m) ×ˢ Finset.Ico 1 s) := by
    rintro ⟨u1, a1⟩ h1 ⟨u2, a2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at h1 h2
    have ha1 : a1 < q := lt_of_lt_of_le h1.2.2 hsq
    have ha2 : a2 < q := lt_of_lt_of_le h2.2.2 hsq
    dsimp at heq
    have hmod : ((n * q ^ m + u1) * q + a1) % q = ((n * q ^ m + u2) * q + a2) % q :=
      congr_arg (· % q) heq
    have hc1 : (n * q ^ m + u1) * q + a1 = a1 + q * (n * q ^ m + u1) := by ring
    have hc2 : (n * q ^ m + u2) * q + a2 = a2 + q * (n * q ^ m + u2) := by ring
    rw [hc1, hc2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
    subst hmod
    have hq_pos : 0 < q := hq.pos
    have hu : u1 = u2 := by nlinarith
    subst hu; rfl
  have hcop_card : shortBCop.card = (s - 1) * s ^ m := by
    rw [hcop_eq, Finset.card_image_of_injOn hinj_cop, Finset.card_product,
      H0_card_pow hq2 hs1 hsq m, Nat.card_Ico, mul_comm]
  refine ⟨hshort_card, hcop_card, ?_⟩
  rw [hshort_card, hcop_card, hm_eq, pow_succ]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  rw [Nat.cast_mul, Nat.cast_sub hs1]
  push_cast
  field_simp [hs_pos.ne', pow_ne_zero m hs_pos.ne']

/-- **Item 1b (`zmod_sum_two_squares_zero_card`):**
    For any odd prime `q` (`2 < q`) and any `ℓ : ℕ` with `Nat.Coprime ℓ q`, the number of residues
    `m ∈ Finset.range q` satisfying `q ∣ m^2 + ℓ^2` equals `1 + chi4 q` (`2` if `q ≡ 1 mod 4`,
    `0` if `q ≡ 3 mod 4`), so `# {m ∈ Finset.range q | ¬ q ∣ m^2 + ℓ^2} = q - 1 - chi4 q`. -/
theorem coprime_m_sq_add_l_sq_mod_q_card {q l : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hcop : Nat.Coprime l q) :
    let badM := (Finset.range q).filter (fun m => q ∣ m ^ 2 + l ^ 2)
    let goodM := (Finset.range q).filter (fun m => ¬ (q ∣ m ^ 2 + l ^ 2))
    (badM.card : ℝ) = 1 + chi4 q ∧
    (goodM.card : ℝ) = (q : ℝ) - 1 - chi4 q := by
  intro badM goodM
  have : Fact q.Prime := ⟨hq⟩
  have hl_ne : (l : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ l := (ZMod.natCast_eq_zero_iff l q).mp h0
    exact (hq.coprime_iff_not_dvd.mp hcop.symm) hdvd
  -- Map `m ∈ badM` bijectively to `{w : ZMod q | w ^ 2 = -1}` via `m ↦ (m : ZMod q) / (l : ZMod q)`.
  let rootsNegOne : Finset (ZMod q) := Finset.univ.filter (fun w : ZMod q => w ^ 2 = -1)
  have hcard_eq : badM.card = rootsNegOne.card := by
    apply Finset.card_bij (fun (m : ℕ) _ => (m : ZMod q) * (l : ZMod q)⁻¹)
    · intro m hm
      simp only [badM, Finset.mem_filter, Finset.mem_range] at hm
      simp only [rootsNegOne, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz0 : ((m ^ 2 + l ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hm.2
      push_cast at hz0
      have hsq : (m : ZMod q) ^ 2 = -(l : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_left hz0
      calc ((m : ZMod q) * (l : ZMod q)⁻¹) ^ 2
          = (m : ZMod q) ^ 2 * ((l : ZMod q)⁻¹) ^ 2 := mul_pow _ _ 2
        _ = (-(l : ZMod q) ^ 2) * ((l : ZMod q) ^ 2)⁻¹ := by rw [hsq, inv_pow]
        _ = -((l : ZMod q) ^ 2 * ((l : ZMod q) ^ 2)⁻¹) := neg_mul _ _
        _ = -1 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hl_ne)]
    · intro m1 hm1 m2 hm2 heq
      simp only [badM, Finset.mem_filter, Finset.mem_range] at hm1 hm2
      have hm_zmod : (m1 : ZMod q) = (m2 : ZMod q) := by
        have := congr_arg (· * (l : ZMod q)) heq
        simpa [mul_assoc, inv_mul_cancel₀ hl_ne] using this
      have hval1 : (m1 : ZMod q).val = m1 := ZMod.val_natCast_of_lt hm1.1
      have hval2 : (m2 : ZMod q).val = m2 := ZMod.val_natCast_of_lt hm2.1
      rw [← hval1, ← hval2, hm_zmod]
    · intro w hw
      simp only [rootsNegOne, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      set z : ZMod q := w * (l : ZMod q)
      refine ⟨z.val, ?_, ?_⟩
      · simp only [badM, Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt z, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val z]
        dsimp [z]
        calc (w * (l : ZMod q)) ^ 2 + (l : ZMod q) ^ 2
            = (w ^ 2 + 1) * (l : ZMod q) ^ 2 := by ring
          _ = (-1 + 1) * (l : ZMod q) ^ 2 := by rw [hw]
          _ = 0 := by ring
      · rw [ZMod.natCast_zmod_val z]
        dsimp [z]
        simp [mul_assoc, mul_inv_cancel₀ hl_ne]
  have hmod2 : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hbad_real : (badM.card : ℝ) = 1 + chi4 q := by
    rw [hcard_eq]
    rcases hmod4 with h1 | h3
    · have hex : ∃ w : ZMod q, w ^ 2 = -1 := by
        obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
        exact ⟨w, by rw [sq]; exact hw.symm⟩
      obtain ⟨w0, hw0⟩ := hex
      have hne_neg : w0 ≠ -w0 := by
        intro heq
        have h2w : (2 : ZMod q) * w0 = 0 := by
          calc (2 : ZMod q) * w0 = w0 + w0 := two_mul w0
            _ = w0 + (-w0) := by nth_rw 2 [heq]
            _ = 0 := add_neg_cancel w0
        have h2_ne : (2 : ZMod q) ≠ 0 := by
          intro h20
          have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
          have := Nat.le_of_dvd (by norm_num) hdvd2
          omega
        have hw0_zero : w0 = 0 := (mul_eq_zero.mp h2w).resolve_left h2_ne
        rw [hw0_zero] at hw0
        norm_num at hw0
      have hroots_eq : rootsNegOne = {w0, -w0} := by
        ext w
        simp only [rootsNegOne, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hw
          have hdiff : (w - w0) * (w + w0) = 0 := by
            calc (w - w0) * (w + w0) = w ^ 2 - w0 ^ 2 := by ring
              _ = -1 - (-1) := by rw [hw, hw0]
              _ = 0 := by ring
          rcases mul_eq_zero.mp hdiff with hsub | hadd
          · left; exact sub_eq_zero.mp hsub
          · right; exact eq_neg_of_add_eq_zero_left hadd
        · rintro (rfl | rfl)
          · exact hw0
          · rw [neg_sq]; exact hw0
      have hcard2 : rootsNegOne.card = 2 := by
        rw [hroots_eq, Finset.card_pair hne_neg]
      rw [hcard2]
      unfold chi4
      have hnot0 : ¬ (q % 2 = 0) := by omega
      simp [hnot0, h1]
      norm_num
    · have hno : ¬ IsSquare (-1 : ZMod q) :=
        (ZMod.exists_sq_eq_neg_one_iff (p := q)).not.mpr (by omega)
      have hempty : rootsNegOne = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [rootsNegOne, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hno ⟨w, by rw [← hw, sq]⟩
      rw [hempty, Finset.card_empty]
      unfold chi4
      have hnot0 : ¬ (q % 2 = 0) := by omega
      have hnot1 : ¬ (q % 4 = 1) := by omega
      simp [hnot0, hnot1]
  have hpart : badM.card + goodM.card = q := by
    have hdisj : Disjoint badM goodM := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
    have hunion : badM ∪ goodM = Finset.range q := by
      ext m
      simp only [badM, goodM, Finset.mem_union, Finset.mem_filter]
      by_cases hd : q ∣ m ^ 2 + l ^ 2 <;> simp [hd]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hgood_real : (goodM.card : ℝ) = (q : ℝ) - 1 - chi4 q := by
    have hsum_r : (badM.card : ℝ) + (goodM.card : ℝ) = (q : ℝ) := by exact_mod_cast hpart
    linarith
  exact ⟨hbad_real, hgood_real⟩

/-- **Item 1c (`q_adic_local_factor_from_counts`) — Full `q`-Adic Local Factor Derivation:**
    Combining:
    1. the short-interval `ℓ`-coprime ratio `shortBCop.card / shortB.card = (s - 1) / s` for `ℓ ∈ B_{q,s}`,
    2. the reduced-residue `m`-coprime ratio `(goodM.card / q) / ((q - 1) / q) = goodM.card / (q - 1)`, and
    3. division by the global `4/π` Euler factor `1 - chi4 q / q` at the odd prime `q`,
    yields verbatim the `q`-adic factor of `C_{q,s}(P)` in Proposition `prop:d20-coprime`:
    `((s - 1) / s) * ((1 - chi4 q / (q - 1)) / (1 - chi4 q / q))`! -/
theorem q_adic_local_factor_from_counts {q s n k' l : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hs2 : 2 ≤ s) (hsq : s ≤ q)
    (hk' : 1 ≤ k') (hn : n ∈ B q s) (hcop_l : Nat.Coprime l q) :
    let shortB := (Finset.Ico (n * q ^ k') ((n + 1) * q ^ k')).filter (· ∈ B q s)
    let shortBCop := shortB.filter (fun m => Nat.Coprime m q)
    let goodM := (Finset.range q).filter (fun m => ¬ (q ∣ m ^ 2 + l ^ 2))
    ((shortBCop.card : ℝ) / (shortB.card : ℝ)) *
      ((((goodM.card : ℝ) / ((q : ℝ) - 1))) / (1 - chi4 q / (q : ℝ))) =
    (((s : ℝ) - 1) / (s : ℝ)) *
      ((1 - chi4 q / ((q : ℝ) - 1)) / (1 - chi4 q / (q : ℝ))) := by
  intro shortB shortBCop goodM
  have h1 := (B_short_interval_coprime_q_count hq hs2 hsq hk' hn).2.2
  have h2 := (coprime_m_sq_add_l_sq_mod_q_card hq hq2 hcop_l).2
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hm_eq : (goodM.card : ℝ) / ((q : ℝ) - 1) = 1 - chi4 q / ((q : ℝ) - 1) := by
    rw [h2]
    field_simp [hqm1_ne]
  dsimp only [shortB, shortBCop, goodM] at h1 hm_eq ⊢
  rw [h1, hm_eq]

/-! ## 3. Item 2: Section 4 Parameter Step (`d_B = log s / log q`, `q ≥ q₀(d)`, `(H1)`–`(H2)`, & Published Inputs) -/

/-- Concrete dimension inequalities `2 ≤ s`, `d ≤ d_B q s`, and `d_B q s < 1` whenever
    `q ≥ 3`, `d > 1/2`, and `q ^ d ≤ s ≤ q - 1`. -/
theorem d_B_bounds_of_interval {q s : ℕ} {d : ℝ}
    (hq : 3 ≤ q) (hd : 1 / 2 < d) (hs_lo : (q : ℝ) ^ d ≤ (s : ℝ)) (hs_hi : s ≤ q - 1) :
    2 ≤ s ∧ d ≤ d_B q s ∧ d_B q s < 1 := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hlog_q_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hqd_gt1 : (1 : ℝ) < (q : ℝ) ^ d := Real.one_lt_rpow hq_gt1 (by linarith)
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := lt_of_lt_of_le hqd_gt1 hs_lo
  have hs2 : 2 ≤ s := by
    have : 1 < s := by exact_mod_cast hs_gt1
    omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
  have hd_le : d ≤ d_B q s := by
    unfold d_B
    rw [le_div_iff₀ hlog_q_pos]
    have hlog_le := Real.log_le_log hqd_pos hs_lo
    rwa [Real.log_rpow (by linarith)] at hlog_le
  have hd_lt1 : d_B q s < 1 := by
    unfold d_B
    rw [div_lt_one hlog_q_pos]
    apply Real.log_lt_log hs_pos
    have hlt_nat : s < q := by omega
    exact_mod_cast hlt_nat
  exact ⟨hs2, hd_le, hd_lt1⟩

/-- Existence of the large-base threshold `q₀(C, η)` in Section 4 (`Verification of (H1)`):
    for any `C > 0` and `η > 0`, there exists `q₀ ≥ 3` such that for all `q ≥ q₀`,
    `C * log(2 q) ≤ q ^ (η / 2)`. -/
theorem exists_q0_threshold (C η : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ q0 : ℕ, 3 ≤ q0 ∧ ∀ q : ℕ, q0 ≤ q → C * Real.log (2 * (q : ℝ)) ≤ (q : ℝ) ^ (η / 2) := by
  set K : ℝ := C * (4 / η) * (2 : ℝ) ^ (η / 4)
  have hK_pos : 0 < K := by positivity
  set q0 : ℕ := max 3 (⌈K ^ (4 / η)⌉₊ + 1)
  refine ⟨q0, le_max_left _ _, fun q hq => ?_⟩
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by linarith
  have hlog_step : Real.log (2 * (q : ℝ)) ≤ (4 / η) * (2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4) := by
    have hrpow_log : Real.log ((2 * (q : ℝ)) ^ (η / 4)) = (η / 4) * Real.log (2 * (q : ℝ)) :=
      Real.log_rpow h2q_pos (η / 4)
    have hle_sub : Real.log ((2 * (q : ℝ)) ^ (η / 4)) ≤ (2 * (q : ℝ)) ^ (η / 4) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul_rpow : (2 * (q : ℝ)) ^ (η / 4) = (2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4) :=
      Real.mul_rpow (by norm_num) hq_pos.le
    have h1 : (η / 4) * Real.log (2 * (q : ℝ)) ≤ (2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 / η by positivity)
    have hcancel : (4 / η) * ((η / 4) * Real.log (2 * (q : ℝ))) = Real.log (2 * (q : ℝ)) := by
      field_simp [hη.ne']
    linarith [ (by ring : (4 / η) * ((2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4)) =
      (4 / η) * (2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4)) ]
  have hK_le : K ≤ (q : ℝ) ^ (η / 4) := by
    have h1 : K ^ (4 / η) ≤ (q : ℝ) := by
      have hq_ge : ⌈K ^ (4 / η)⌉₊ + 1 ≤ q := le_trans (le_max_right _ _) hq
      have hq_r : (⌈K ^ (4 / η)⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
      linarith [Nat.le_ceil (K ^ (4 / η))]
    have h2 : (K ^ (4 / η)) ^ (η / 4) ≤ (q : ℝ) ^ (η / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul hK_pos.le, show (4 / η) * (η / 4) = 1 by field_simp [hη.ne'],
      Real.rpow_one] at h2
    exact h2
  calc C * Real.log (2 * (q : ℝ))
      ≤ C * ((4 / η) * (2 : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4)) :=
        mul_le_mul_of_nonneg_left hlog_step hC.le
    _ = K * (q : ℝ) ^ (η / 4) := by dsimp [K]; ring
    _ ≤ (q : ℝ) ^ (η / 4) * (q : ℝ) ^ (η / 4) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (q : ℝ) ^ (η / 2) := by
        rw [← Real.rpow_add hq_pos]
        congr 1; ring

/-- **Item 2a (`H1_bound_from_maynard_step`):**
    Given the single-step discrete `L¹` bound `∫₀¹ |F_{q^{k'}, B}(θ)| dθ ≤ (C * log(2s) / s)^{k'}`
    from Maynard (2019, Lemma 4.3) + Dirichlet kernel, whenever `q ≥ 3`, `C * log(2q) ≤ q^{η/2}`,
    `1/2 < d`, `0 < η < d - 1/2`, and `q^d ≤ s ≤ q - 1`, setting `α_B := 1 - d_B q s + η`:
    1. `α_B < 1 / 2`, and
    2. `(C * log(2s) / s) ^ k' ≤ ((q ^ k' : ℕ) : ℝ) ^ (-(1 - α_B))` for every `k' : ℕ`. -/
theorem H1_bound_from_maynard_step {q s : ℕ} {C d η : ℝ}
    (hq : 3 ≤ q) (hC : 0 < C) (hd : 1 / 2 < d) (hη0 : 0 < η) (hη_lt : η < d - 1 / 2)
    (hq_large : C * Real.log (2 * (q : ℝ)) ≤ (q : ℝ) ^ (η / 2))
    (hs_lo : (q : ℝ) ^ d ≤ (s : ℝ)) (hs_hi : s ≤ q - 1) (k' : ℕ) :
    let α_B := 1 - d_B q s + η
    α_B < 1 / 2 ∧
    (C * Real.log (2 * (s : ℝ)) / (s : ℝ)) ^ k' ≤ ((q ^ k' : ℕ) : ℝ) ^ (-(1 - α_B)) := by
  intro α_B
  obtain ⟨hs2, hd_le, _⟩ := d_B_bounds_of_interval hq hd hs_lo hs_hi
  have hα_lt : α_B < 1 / 2 := by dsimp [α_B]; linarith
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_lt_q : (s : ℝ) < (q : ℝ) := by
    have : s < q := by omega
    exact_mod_cast this
  have hlog_le : Real.log (2 * (s : ℝ)) ≤ Real.log (2 * (q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hq_rpow_eta : (q : ℝ) ^ (η / 2) ≤ (q : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hnum_le : C * Real.log (2 * (s : ℝ)) ≤ (q : ℝ) ^ η :=
    le_trans (mul_le_mul_of_nonneg_left hlog_le hC.le) (le_trans hq_large hq_rpow_eta)
  have hs_eq_rpow : (s : ℝ) = (q : ℝ) ^ (d_B q s) := by
    rw [Real.rpow_def_of_pos hq_pos]
    unfold d_B
    have hlog_q_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have : Real.log (q : ℝ) * (Real.log (s : ℝ) / Real.log (q : ℝ)) = Real.log (s : ℝ) := by
      field_simp [hlog_q_ne]
    rw [this, Real.exp_log hs_pos]
  have hstep : C * Real.log (2 * (s : ℝ)) / (s : ℝ) ≤ (q : ℝ) ^ (-(1 - α_B)) := by
    calc C * Real.log (2 * (s : ℝ)) / (s : ℝ)
        ≤ (q : ℝ) ^ η / (s : ℝ) := div_le_div_of_nonneg_right hnum_le hs_pos.le
      _ = (q : ℝ) ^ η / (q : ℝ) ^ (d_B q s) := by rw [hs_eq_rpow]
      _ = (q : ℝ) ^ (η - d_B q s) := (Real.rpow_sub hq_pos η (d_B q s)).symm
      _ = (q : ℝ) ^ (-(1 - α_B)) := by congr 1; dsimp [α_B]; ring
  have hnonneg : 0 ≤ C * Real.log (2 * (s : ℝ)) / (s : ℝ) := by
    have hlog2s : 0 ≤ Real.log (2 * (s : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hpow : (C * Real.log (2 * (s : ℝ)) / (s : ℝ)) ^ k' ≤ ((q : ℝ) ^ (-(1 - α_B))) ^ k' :=
    pow_le_pow_left₀ hnonneg hstep k'
  have hrhs : ((q : ℝ) ^ (-(1 - α_B))) ^ k' = ((q ^ k' : ℕ) : ℝ) ^ (-(1 - α_B)) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 - α_B))) k', ← Real.rpow_mul hq_pos.le]
    push_cast
    rw [mul_comm, Real.rpow_mul hq_pos.le, Real.rpow_natCast]
  exact ⟨hα_lt, hrhs ▸ hpow⟩

/-- Pointwise bound `‖f_B s θ‖ ≤ 1` for `s ≥ 1`. -/
lemma norm_f_B_le_one {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    ‖f_B s θ‖ ≤ 1 := by
  unfold f_B
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsum : ‖∑ a ∈ Finset.range s, eChar ((a : ℝ) * θ)‖ ≤ (s : ℝ) := by
    calc ‖∑ a ∈ Finset.range s, eChar ((a : ℝ) * θ)‖
        ≤ ∑ a ∈ Finset.range s, ‖eChar ((a : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _a ∈ Finset.range s, (1 : ℝ) := by simp_rw [norm_eChar]
      _ = (s : ℝ) := by simp
  calc (s : ℝ)⁻¹ * ‖∑ a ∈ Finset.range s, eChar ((a : ℝ) * θ)‖
      ≤ (s : ℝ)⁻¹ * (s : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hs_pos.ne'

lemma prod_norm_f_B_le_one {s : ℕ} (hs1 : 1 ≤ s) (g : ℕ → ℝ) :
    ∀ m : ℕ, (∏ i ∈ Finset.range m, ‖f_B s (g i)‖) ≤ 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ]
    have h1 := prod_norm_f_B_le_one hs1 g m
    have h2 := norm_nonneg (f_B s (g m))
    have h3 := norm_f_B_le_one hs1 (g m)
    nlinarith

/-- Truncated Fourier domination `‖F_{q^{k'}, B}(θ)‖ ≤ ‖F_{q^{k₁}, B}(θ)‖` for `k₁ ≤ k'`
    (used in both `(H2)` Case 2 and `lem:replacement` Part 1). -/
theorem norm_F_B_le_prefix {q s k1 k' : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (hk : k1 ≤ k') (θ : ℝ) :
    ‖F_B q s (q ^ k') θ‖ ≤ ‖F_B q s (q ^ k1) θ‖ := by
  have hsplit : k' = k1 + (k' - k1) := (Nat.add_sub_of_le hk).symm
  rw [hsplit, H0_fourier_prod hq hs1 hsq (k1 + (k' - k1)) θ, Finset.prod_range_add,
    norm_mul, ← H0_fourier_prod hq hs1 hsq k1 θ]
  have htail_le : ‖∏ i ∈ Finset.range (k' - k1), f_B s ((q : ℝ) ^ (k1 + i) * θ)‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_norm_f_B_le_one hs1 (fun i => (q : ℝ) ^ (k1 + i) * θ) (k' - k1)
  calc ‖F_B q s (q ^ k1) θ‖ * ‖∏ i ∈ Finset.range (k' - k1), f_B s ((q : ℝ) ^ (k1 + i) * θ)‖
      ≤ ‖F_B q s (q ^ k1) θ‖ * 1 := mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
    _ = ‖F_B q s (q ^ k1) θ‖ := mul_one _

/-- **Item 2b (`H2_case2_reduces_to_case1`):**
    Formalizes the `(H2)` Case 2 → Case 1 reduction: for `U = q^c`, `V = q^{k₂}`, `Nat.Coprime r₁ q`,
    and `Nat.Coprime a r₁` (`r₁ > 0`), `q^c * a` remains coprime to `r₁` and
    `‖F_{U V, B}(a / r₁ + g / q^c)‖ ≤ ‖F_{V, B}(q^c a / r₁)‖`. -/
theorem H2_case2_reduces_to_case1 {q s c k2 a r1 : ℕ} (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (hr1_pos : 0 < r1) (hcop_q : Nat.Coprime r1 q) (hcop_a : Nat.Coprime a r1) (g : ℤ) :
    Nat.Coprime (q ^ c * a) r1 ∧
    ‖F_B q s (q ^ c * q ^ k2) ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / ((q ^ c : ℕ) : ℝ))‖ ≤
      ‖F_B q s (q ^ k2) (((q ^ c * a : ℕ) : ℝ) / (r1 : ℝ))‖ := by
  have hcop_prod : Nat.Coprime (q ^ c * a) r1 :=
    Nat.Coprime.mul_left (hcop_q.symm.pow_left c) hcop_a
  refine ⟨hcop_prod, ?_⟩
  have hsplit := H0_fourier_q_adic_split hq hs1 hsq c k2 (q ^ c) (dvd_refl _)
    (pow_ne_zero c (by omega)) (a : ℤ) (r1 : ℤ) g (by exact_mod_cast hr1_pos.ne')
  dsimp only at hsplit
  push_cast at hsplit ⊢
  rw [hsplit, norm_mul]
  have h0 : F_B q s 1 ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / (q : ℝ) ^ c) = 1 := by
    simpa using H0_fourier_prod hq hs1 hsq 0 ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / (q : ℝ) ^ c)
  have hu_le : ‖F_B q s (q ^ c) ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / (q : ℝ) ^ c)‖ ≤ 1 := by
    simpa [pow_zero, h0] using
      norm_F_B_le_prefix hq hs1 hsq (Nat.zero_le c)
        ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / (q : ℝ) ^ c)
  calc ‖F_B q s (q ^ c) ((a : ℝ) / (r1 : ℝ) + (g : ℝ) / (q : ℝ) ^ c)‖ *
        ‖F_B q s (q ^ k2) ((q : ℝ) ^ c * (a : ℝ) / (r1 : ℝ))‖
      ≤ 1 * ‖F_B q s (q ^ k2) ((q : ℝ) ^ c * (a : ℝ) / (r1 : ℝ))‖ :=
        mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
    _ = ‖F_B q s (q ^ k2) ((q : ℝ) ^ c * (a : ℝ) / (r1 : ℝ))‖ := one_mul _

/-- **Item 2c (`section4_parameter_inequalities`) — Complete Elementary Parameter Step of Section 4:**
    For `3/4 < d`, `q ≥ 3`, and `q^d ≤ s ≤ q - 1`, with concrete `d_B q s = log s / log q`,
    there exist `η > 0` and `ε > 0` such that `α_B := 1 - d_B q s + η` satisfies ALL inequalities
    required by `(H1)`, `lem:replacement` Parts 1–2, and `prop:d20-coprime`:
    1. `d ≤ d_B q s < 1`;
    2. `α_B < 1 / 2`;
    3. `3 * d_B q s - α_B > 2` (Vaughan/Type I/Type II consistency `(eq:consistency)`);
    4. `0 < ε < (1 - 2 * α_B) / 6`;
    5. `1 - 2 * α_B - 3 * ε > (1 - 2 * α_B) / 2` and `(1 - 2 * α_B) / 2 > 0` (major/Farey decay in `Q`);
    6. `(1 - d_B q s) / 2 + ε < (1 - α_B) / 2 - 3 * ε` (nonempty Type II bilinear range `(eq:ranges)`). -/
theorem section4_parameter_inequalities {q s : ℕ} {d : ℝ}
    (hq : 3 ≤ q) (hd : 3 / 4 < d) (hs_lo : (q : ℝ) ^ d ≤ (s : ℝ)) (hs_hi : s ≤ q - 1) :
    d ≤ d_B q s ∧ d_B q s < 1 ∧
    ∃ η ε : ℝ,
      0 < η ∧
      0 < ε ∧
      let α_B := 1 - d_B q s + η
      α_B < 1 / 2 ∧
      3 * d_B q s - α_B > 2 ∧
      ε < (1 - 2 * α_B) / 6 ∧
      (1 - 2 * α_B) / 2 > 0 ∧
      1 - 2 * α_B - 3 * ε > (1 - 2 * α_B) / 2 ∧
      (1 - d_B q s) / 2 + ε < (1 - α_B) / 2 - 3 * ε := by
  obtain ⟨_, hd_le, hd_lt1⟩ := d_B_bounds_of_interval hq (by linarith) hs_lo hs_hi
  refine ⟨hd_le, hd_lt1, ?_⟩
  set η := min (d - 1 / 2) (4 * d - 3) / 2
  have hη_pos : 0 < η := by
    have : 0 < min (d - 1 / 2) (4 * d - 3) := lt_min (by linarith) (by linarith)
    positivity
  have hη_lt1 : η < d - 1 / 2 :=
    lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_left _ _)
  have hη_lt2 : η < 4 * d - 3 :=
    lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_right _ _)
  set α_B := 1 - d_B q s + η
  have hα_lt : α_B < 1 / 2 := by dsimp [α_B]; linarith
  have hcons : 3 * d_B q s - α_B > 2 := by dsimp [α_B]; linarith
  set ε := (1 - 2 * α_B) / 12
  refine ⟨η, ε, hη_pos, by dsimp [ε]; linarith, hα_lt, hcons, by dsimp [ε]; linarith,
    by linarith, by dsimp [ε]; linarith, ?_⟩
  dsimp [ε, α_B]
  linarith

/-! ## 4. Item 3: `lem:replacement` (Elementary Steps Proved vs. Published Analytic `Prop`s) -/

/-- **Item 3a (`farey_dyadic_spacing`):**
    Distinct rational points `a₁ / r₁ ≠ a₂ / r₂` with dyadic denominators `R ≤ r₁, r₂ ≤ 2 * R`
    (`0 < R`) are separated by at least `1 / (4 * R^2)` (the Farey `≫ R^{-2}` spacing step in
    `lem:replacement` Proof of `(eq:farey)`). -/
theorem farey_dyadic_spacing {R : ℝ} {r1 r2 : ℕ} {a1 a2 : ℤ}
    (hR : 0 < R) (hr1_lo : R ≤ (r1 : ℝ)) (hr1_hi : (r1 : ℝ) ≤ 2 * R)
    (hr2_lo : R ≤ (r2 : ℝ)) (hr2_hi : (r2 : ℝ) ≤ 2 * R)
    (hne : (a1 : ℝ) / (r1 : ℝ) ≠ (a2 : ℝ) / (r2 : ℝ)) :
    |(a1 : ℝ) / (r1 : ℝ) - (a2 : ℝ) / (r2 : ℝ)| ≥ 1 / (4 * R ^ 2) := by
  have hr1_pos : (0 : ℝ) < (r1 : ℝ) := lt_of_lt_of_le hR hr1_lo
  have hr2_pos : (0 : ℝ) < (r2 : ℝ) := lt_of_lt_of_le hR hr2_lo
  have hnum_ne : a1 * (r2 : ℤ) - a2 * (r1 : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff hr1_pos.ne' hr2_pos.ne']
    have hcast : ((a1 * (r2 : ℤ) - a2 * (r1 : ℤ) : ℤ) : ℝ) = 0 := by rw [h0]; simp
    push_cast at hcast
    linarith
  have habs_ge1 : (1 : ℝ) ≤ |((a1 * (r2 : ℤ) - a2 * (r1 : ℤ) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |a1 * (r2 : ℤ) - a2 * (r1 : ℤ)| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hdiff : (a1 : ℝ) / (r1 : ℝ) - (a2 : ℝ) / (r2 : ℝ) =
      ((a1 * (r2 : ℤ) - a2 * (r1 : ℤ) : ℤ) : ℝ) / ((r1 : ℝ) * (r2 : ℝ)) := by
    push_cast
    field_simp [hr1_pos.ne', hr2_pos.ne']
  have hden_le : (r1 : ℝ) * (r2 : ℝ) ≤ 4 * R ^ 2 := by nlinarith
  rw [hdiff, abs_div, abs_of_pos (mul_pos hr1_pos hr2_pos)]
  calc |((a1 * (r2 : ℤ) - a2 * (r1 : ℤ) : ℤ) : ℝ)| / ((r1 : ℝ) * (r2 : ℝ))
      ≥ 1 / ((r1 : ℝ) * (r2 : ℝ)) :=
        div_le_div_of_nonneg_right habs_ge1 (mul_pos hr1_pos hr2_pos).le
    _ ≥ 1 / (4 * R ^ 2) :=
        one_div_le_one_div_of_le (mul_pos hr1_pos hr2_pos) hden_le

/-- **Item 3b (`lem_replacement_dyadic_scale_algebra`):**
    Formalizes the elementary two-regime scale-selection and dyadic-summand algebra of
    `lem:replacement` Proof of `(eq:farey)`:
    For `1 ≤ Q ≤ R ≤ DN`, `1 ≤ Y'`, `0 < α_B < 1/2`, `0 < ε < (1 - 2 * α_B) / 6`, and
    `Y₁` satisfying either:
    - Regime 1 (`R^2 ≤ Y'` and `(1 / q) * R^2 ≤ Y₁ ≤ R^2` with `q ≥ 2`), or
    - Regime 2 (`Y' < R^2` and `Y₁ = Y'`),
    we have:
    1. `(R^2 + Y₁) * Y₁^{-(1 - α_B) + ε} ≤ 2 * (q : ℝ) * (R ^ (2 * α_B + 2 * ε) + R ^ 2 * (Y') ^ (-(1 - α_B) + ε))`, and
    2. dividing by `R` and multiplying by `R^ε` bounds each dyadic scale by
       `Q ^ (-(1 - 2 * α_B) + 3 * ε) + (DN) ^ (1 + ε) * (Y') ^ (-(1 - α_B) + ε)`. -/
theorem lem_replacement_dyadic_scale_algebra
    {q : ℕ} (hq : 2 ≤ q) {Q R DN Y' Y1 α_B ε : ℝ}
    (hQ1 : 1 ≤ Q) (hQR : Q ≤ R) (hRDN : R ≤ DN) (hY'1 : 1 ≤ Y')
    (_hα0 : 0 < α_B) (_hα_half : α_B < 1 / 2)
    (hε0 : 0 < ε) (hε_hi : ε < (1 - 2 * α_B) / 6)
    (hreg : (R ^ 2 ≤ Y' ∧ R ^ 2 / (q : ℝ) ≤ Y1 ∧ Y1 ≤ R ^ 2) ∨ (Y' < R ^ 2 ∧ Y1 = Y')) :
    (R ^ 2 + Y1) * Y1 ^ (-(1 - α_B) + ε) ≤
      2 * (q : ℝ) * (R ^ (2 * α_B + 2 * ε) + R ^ 2 * (Y') ^ (-(1 - α_B) + ε)) ∧
    (R ^ (2 * α_B + 2 * ε) + R ^ 2 * (Y') ^ (-(1 - α_B) + ε)) * R ^ (-1 + ε) ≤
      Q ^ (-(1 - 2 * α_B) + 3 * ε) + DN ^ (1 + ε) * (Y') ^ (-(1 - α_B) + ε) := by
  have hexp_neg : -(1 - α_B) + ε ≤ 0 := by linarith
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans hQ1 hQR)
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ1
  have hDN_pos : 0 < DN := lt_of_lt_of_le hR_pos hRDN
  have hY'_pos : 0 < Y' := lt_of_lt_of_le (by norm_num) hY'1
  constructor
  · rcases hreg with ⟨_, hY1_lo, hY1_hi⟩ | ⟨hY'_lt, hY1_eq⟩
    · have hR2q_pos : 0 < R ^ 2 / (q : ℝ) := div_pos (sq_pos_of_pos hR_pos) hq_pos
      have hY1_pos : 0 < Y1 := lt_of_lt_of_le hR2q_pos hY1_lo
      have hrpow_anti : Y1 ^ (-(1 - α_B) + ε) ≤ (R ^ 2 / (q : ℝ)) ^ (-(1 - α_B) + ε) := by
        have hpos_exp : 0 ≤ (1 - α_B) - ε := by linarith
        have h1 : (R ^ 2 / (q : ℝ)) ^ ((1 - α_B) - ε) ≤ Y1 ^ ((1 - α_B) - ε) :=
          Real.rpow_le_rpow hR2q_pos.le hY1_lo hpos_exp
        have he1 : -(1 - α_B) + ε = -((1 - α_B) - ε) := by ring
        rw [he1, Real.rpow_neg hY1_pos.le, Real.rpow_neg hR2q_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hR2q_pos _) h1
      have hdiv_rpow : (R ^ 2 / (q : ℝ)) ^ (-(1 - α_B) + ε) ≤
          (q : ℝ) * R ^ (-2 + 2 * α_B + 2 * ε) := by
        rw [Real.div_rpow (sq_pos_of_pos hR_pos).le hq_pos.le,
          show (R ^ 2) ^ (-(1 - α_B) + ε) = R ^ (-2 + 2 * α_B + 2 * ε) by
            rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; push_cast; congr 1; ring]
        have hq_inv : ((q : ℝ) ^ (-(1 - α_B) + ε))⁻¹ = (q : ℝ) ^ (1 - α_B - ε) := by
          rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
        rw [div_eq_mul_inv, mul_comm, hq_inv]
        have hq_le : (q : ℝ) ^ (1 - α_B - ε) ≤ (q : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_one] at hq_le
        exact mul_le_mul_of_nonneg_right hq_le (by positivity)
      have hsum_R2 : R ^ 2 + Y1 ≤ 2 * R ^ 2 := by linarith
      calc (R ^ 2 + Y1) * Y1 ^ (-(1 - α_B) + ε)
          ≤ (2 * R ^ 2) * ((q : ℝ) * R ^ (-2 + 2 * α_B + 2 * ε)) :=
            mul_le_mul hsum_R2 (le_trans hrpow_anti hdiv_rpow) (by positivity) (by positivity)
        _ = 2 * (q : ℝ) * (R ^ (2 : ℝ) * R ^ (-2 + 2 * α_B + 2 * ε)) := by
            rw [Real.rpow_two]; ring
        _ = 2 * (q : ℝ) * R ^ (2 * α_B + 2 * ε) := by
            rw [← Real.rpow_add hR_pos]; congr 2; ring
        _ ≤ 2 * (q : ℝ) * (R ^ (2 * α_B + 2 * ε) + R ^ 2 * (Y') ^ (-(1 - α_B) + ε)) := by
            have hnonneg : 0 ≤ R ^ 2 * (Y') ^ (-(1 - α_B) + ε) := by positivity
            nlinarith
    · rw [hY1_eq]
      have hsum_R2 : R ^ 2 + Y' ≤ 2 * R ^ 2 := by linarith
      have h1 : (R ^ 2 + Y') * (Y') ^ (-(1 - α_B) + ε) ≤ 2 * (R ^ 2 * (Y') ^ (-(1 - α_B) + ε)) := by
        have hp : 0 ≤ (Y') ^ (-(1 - α_B) + ε) := by positivity
        nlinarith
      have hnonneg1 : 0 ≤ R ^ (2 * α_B + 2 * ε) := by positivity
      have hnonneg2 : 0 ≤ R ^ 2 * (Y') ^ (-(1 - α_B) + ε) := by positivity
      nlinarith
  · rw [add_mul]
    have ht1 : R ^ (2 * α_B + 2 * ε) * R ^ (-1 + ε) ≤ Q ^ (-(1 - 2 * α_B) + 3 * ε) := by
      rw [← Real.rpow_add hR_pos,
        show 2 * α_B + 2 * ε + (-1 + ε) = -((1 - 2 * α_B) - 3 * ε) by ring]
      have he_eq : -(1 - 2 * α_B) + 3 * ε = -((1 - 2 * α_B) - 3 * ε) := by ring
      rw [he_eq, Real.rpow_neg hR_pos.le, Real.rpow_neg hQ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _)
        (Real.rpow_le_rpow hQ_pos.le hQR (by linarith))
    have ht2 : R ^ 2 * (Y') ^ (-(1 - α_B) + ε) * R ^ (-1 + ε) ≤
        DN ^ (1 + ε) * (Y') ^ (-(1 - α_B) + ε) := by
      have hR_comb : R ^ 2 * R ^ (-1 + ε) = R ^ (1 + ε) := by
        rw [← Real.rpow_two, ← Real.rpow_add hR_pos]; congr 1; ring
      have hrearr : R ^ 2 * (Y') ^ (-(1 - α_B) + ε) * R ^ (-1 + ε) =
          (R ^ 2 * R ^ (-1 + ε)) * (Y') ^ (-(1 - α_B) + ε) := by ring
      rw [hrearr, hR_comb]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hR_pos.le hRDN (by linarith)) (by positivity)
    linarith

/-! ### Named Published Analytic Inputs (Quoting Published Sources Verbatim, Zero D20 Steps) -/

/-- **Published Input 1 (`MaynardDiscreteL1Step`):**
    Maynard (2019, *Invent. Math.* **217**, Lemma 4.3) + Dirichlet kernel `L¹` estimate on
    `f_B(θ) = s⁻¹ ∑_{a < s} e(a θ)`: there is an absolute constant `C ≥ 1` such that for all
    `q ≥ 3`, `2 ≤ s ≤ q - 1`, and `k' : ℕ`,
    `∫₀¹ ‖F_{q^{k'}, B}(θ)‖ dθ ≤ (C * log(2s) / s) ^ k'`. -/
def MaynardDiscreteL1Step : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (q s k' : ℕ), 3 ≤ q → 2 ≤ s → s ≤ q - 1 →
    (∫ θ in (0 : ℝ)..1, ‖F_B q s (q ^ k') θ‖) ≤
      (C * Real.log (2 * (s : ℝ)) / (s : ℝ)) ^ k'

/-- **Published Input 2 (`GallagherBernsteinTrigL1`):**
    Gallagher's 1D Sobolev inequality on `ℝ/ℤ` combined with Bernstein's `L¹` derivative inequality
    for trigonometric polynomials of degree `< Y₁` (`P(θ) = F_{Y₁, B}(θ)`): there is an absolute
    constant `C_GB > 0` such that for every `R ≥ 1`, `Y₁ ≥ 1`, and real shift `β : ℝ`,
    `∑_{R ≤ r < 2R} ∑_{1 ≤ a ≤ r, gcd(a,r)=1} ‖F_{Y₁, B}(a/r + β)‖ ≤ C_GB (R² + Y₁) ∫₀¹ ‖F_{Y₁, B}(θ)‖ dθ`. -/
def GallagherBernsteinTrigL1 : Prop :=
  ∃ C_GB : ℝ, 0 < C_GB ∧ ∀ (q s Y1 : ℕ) (R β : ℝ),
    2 ≤ q → 1 ≤ s → s ≤ q → 1 ≤ Y1 → 1 ≤ R →
    (∑ r ∈ Finset.Ico ⌈R⌉₊ ⌈2 * R⌉₊,
      ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
        ‖F_B q s Y1 ((a : ℝ) / (r : ℝ) + β)‖) ≤
      C_GB * (R ^ 2 + (Y1 : ℝ)) * (∫ θ in (0 : ℝ)..1, ‖F_B q s Y1 θ‖)

/-- **Published Input 3 (`DivisorPowerBound`):**
    Standard pointwise divisor bound `τ(r) ≤ C_τ r^ε` for every `ε > 0` and `r ≥ 1`. -/
def DivisorPowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C_tau : ℝ, 0 < C_tau ∧
    ∀ r : ℕ, 1 ≤ r → ((Nat.divisors r).card : ℝ) ≤ C_tau * (r : ℝ) ^ ε

/-- **Published Input 4 (`PrattLemma31TypeI`):**
    Pratt (2020, *Proc. Lond. Math. Soc.* (3) **120**, Lemma 3.1, via Fouvry–Iwaniec):
    For any finite subset `S ⊆ [0, x^{1/2}] ∩ ℕ`, the Gaussian Type I remainder up to level
    `D ≤ x^{d_S - ε}` depends only on the `L²` cardinality `|S|` (`|S| ≍ x^{d_S / 2}`) and saves
    arbitrary powers `(log x)^{-A}`. -/
def PrattLemma31TypeI
    (TypeIRem : Set ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (q s : ℕ) (ε A : ℝ), 3 ≤ q → 2 ≤ s → s ≤ q - 1 → 0 < ε → 0 < A →
    ∃ C_I > 0, ∃ X0 ≥ (3 : ℝ), ∀ x ≥ X0, ∀ D : ℝ,
      1 ≤ D → D ≤ x ^ (d_B q s - ε) →
      |TypeIRem (B q s) x D| ≤
        C_I * x ^ ((1 + d_B q s) / 2) * (Real.log x) ^ (-A)

/-- **Published Input 5 (`PrattProp41SieveMainTerm`):**
    Pratt (2020, Proposition 4.1 & Section 5 fundamental lemma of the sieve):
    Evaluates the main term after removing `(ℓ, Π) = 1` (`Π = ∏_{p ≤ P} p`,
    `(log log x)^4 ≤ log P ≤ √(log x) / log log x`) in terms of the prime-`p` local sieve densities
    (specifically taking the `q`-coprime short-interval density `ρ_q` and `m`-coprime count at `q`
    as explicit parameters rather than hard-coding `C_{q,s}(P)`). -/
def PrattProp41SieveMainTerm
    (SieveMainTerm : Set ℕ → (ℝ → ℕ) → ℝ → ℝ)
    (EulerProdNeQ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (q s : ℕ) (A : ℝ) (P_of : ℝ → ℕ),
    q.Prime → 2 < q → 2 ≤ s → s ≤ q - 1 → 0 < A →
    (∀ x ≥ (16 : ℝ), (Real.log (Real.log x)) ^ 4 ≤ Real.log (P_of x : ℝ) ∧
      Real.log (P_of x : ℝ) ≤ Real.sqrt (Real.log x) / Real.log (Real.log x)) →
    let ρ_q := ((s : ℝ) - 1) / (s : ℝ)
    let m_fac_q := (1 - chi4 q / ((q : ℝ) - 1)) / (1 - chi4 q / (q : ℝ))
    ∃ C_M > 0, ∃ X0 ≥ (16 : ℝ), ∀ x ≥ X0,
      |SieveMainTerm (B q s) P_of x -
        (4 / Real.pi) * ρ_q * m_fac_q * EulerProdNeQ q (P_of x) *
          (∑ l ∈ (Finset.range (⌊Real.sqrt x⌋₊ + 1)).filter (· ∈ B q s),
            Real.sqrt (x - (l : ℝ) ^ 2))| ≤
        C_M * x ^ ((1 + d_B q s) / 2) * (Real.log x) ^ (-A)

/-- **Published Input 6 (`PrattSection10HeckeTypeII`):**
    Pratt (2020, Section 10): Once the congruence `ℓ₂ ≡ b ℓ₁ (mod |Δ'|)` has been removed on
    `N ∈ [x^{(1 - d_B)/2 + ε}, x^{(1 - α_B)/2 - 3ε}]`, the remaining Möbius Type II sum on `ℚ(i)` is
    bounded via Hecke `L`-function zero-free regions / cancellation, independent of digit structure
    beyond `#(B ∩ [0, x^{1/2}]) ≍ x^{d_B / 2}`. -/
def PrattSection10HeckeTypeII
    (DecoupledTypeII : Set ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (q s : ℕ) (α_B ε A : ℝ),
    q.Prime → 2 < q → 2 ≤ s → s ≤ q - 1 →
    0 < α_B → α_B < 1 / 2 → 0 < ε →
    (1 - d_B q s) / 2 + ε < (1 - α_B) / 2 - 3 * ε → 0 < A →
    ∃ C_II > 0, ∃ X0 ≥ (16 : ℝ), ∀ x ≥ X0, ∀ N : ℝ,
      x ^ ((1 - d_B q s) / 2 + ε) ≤ N → N ≤ x ^ ((1 - α_B) / 2 - 3 * ε) →
      |DecoupledTypeII (B q s) x N| ≤
        C_II * x ^ ((1 + d_B q s) / 2) * (Real.log x) ^ (-A)

#print axioms H0_self_similarity
#print axioms H0_card_pow
#print axioms H0_card_eq_rpow_d_B
#print axioms H0_fourier_prod
#print axioms H0_fourier_q_adic_split
#print axioms B_short_interval_coprime_q_count
#print axioms coprime_m_sq_add_l_sq_mod_q_card
#print axioms q_adic_local_factor_from_counts
#print axioms d_B_bounds_of_interval
#print axioms exists_q0_threshold
#print axioms H1_bound_from_maynard_step
#print axioms norm_F_B_le_prefix
#print axioms H2_case2_reduces_to_case1
#print axioms section4_parameter_inequalities
#print axioms farey_dyadic_spacing
#print axioms lem_replacement_dyadic_scale_algebra

end DigitSums.D20LocalFactorQ
