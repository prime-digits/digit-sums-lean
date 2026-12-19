import Mathlib
import DigitSums.H1.FullLevelJoint

/-!
# Paper 1 v4.3, Section 5: parameter bookkeeping of `prop:high-full` and `prop:term-full`

Elementary steps (class (i) of the step map), with the v4.3 parameters
`δ₀ = ε/10`, `δ = ε/100`:

* `shell_level_exponents` : the shell reduction ("`N^{1/2-ε} < (b^{n'})^{1/2-3ε/4}` and
  `N^{1/3-ε} < (b^{n'})^{1/3-3ε/4}`" for `n' ≥ (1-ε/4)n`).
* `setup_constants` : `(eq:Q1-kappa)` gives `Q₁ ≤ min(exp(n/160000), N^{δ/10})`,
  `b^{100κn} ≤ Q₁`, and `κ ≤ κ_*(b)` (so `prop:base-endblock-char` applies at width `κ`).
* `ws_bound_consequences` : the consequences of `(eq:Ws-bound)` quoted in `prop:high-full`
  Steps 2-3 (`T₀^{32} ≪ N^{δ/2}`, `ε* ≤ N^{-ε/2}` given `B* ≥ N^ε`, `A ≥ B^{JW_s}`,
  `T₀^{200} ≤ N^δ`).
* `step2_split_wf`, `step2_split_unf` : `prop:high-full` Step 2 (also used verbatim in
  `prop:term-full` Step 4): "In both cases `D₁/A ≤ N^{-δ}` and `B/(D₁D₂²) ≥ N^ε`."
* `step2_diagonal_exponent` : "`N²D₁/A + NQ² = O(N^{2-min(δ,2ε)})`".
-/

noncomputable section

namespace DigitSums.H1.FullLevel

/-- **Shell reduction (Section 5, first paragraph).**  "On each of the at most `n` top shells
`[b^{n'-1}, b^{n'})` with `(1-ε/4)n ≤ n' ≤ n`, ... `N^{1/2-ε} < (b^{n'})^{1/2-3ε/4}` and
`N^{1/3-ε} < (b^{n'})^{1/3-3ε/4}`" (exponents of `b`, `N = b^n`). -/
theorem shell_level_exponents (ε n n' : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (hn : 0 < n)
    (hn' : (1 - ε / 4) * n ≤ n') :
    n * (1 / 2 - ε) < n' * (1 / 2 - 3 * ε / 4) ∧ n * (1 / 3 - ε) < n' * (1 / 3 - 3 * ε / 4) := by
  constructor
  · have h1 : (1 - ε / 4) * n * (1 / 2 - 3 * ε / 4) ≤ n' * (1 / 2 - 3 * ε / 4) :=
      mul_le_mul_of_nonneg_right hn' (by linarith)
    nlinarith [mul_pos hε hn, mul_pos (mul_pos hε hε) hn]
  · have h1 : (1 - ε / 4) * n * (1 / 3 - 3 * ε / 4) ≤ n' * (1 / 3 - 3 * ε / 4) :=
      mul_le_mul_of_nonneg_right hn' (by linarith)
    nlinarith [mul_pos hε hn, mul_pos (mul_pos hε hε) hn]

/-- `c_{Q₁} := min(1/160000, δ log b/10)` (`eq:Q1-kappa`). -/
def cQ1 (b : ℕ) (ε : ℝ) : ℝ := min (1 / 160000) ((ε / 100) * Real.log b / 10)

/-- `κ := min(c_{Q₁}/(100 log b), 1/100, ε/10000)` (`eq:Q1-kappa`). -/
def kappa (b : ℕ) (ε : ℝ) : ℝ := min (min (cQ1 b ε / (100 * Real.log b)) (1 / 100)) (ε / 10000)

/-- `κ_*(b) = min(1/100, 1/(320000 log b))` (proof of `prop:base-endblock`). -/
def kappaStar (b : ℕ) : ℝ := min (1 / 100) (1 / (320000 * Real.log b))

/-- **Setup constants (`eq:Q1-kappa`).**  "so `Q₁ ≤ min(exp(n/160000), N^{δ/10})` and
`b^{100κn} ≤ Q₁`" (in logarithms: `c_{Q₁} ≤ 1/160000`, `c_{Q₁} ≤ (δ/10) log b`,
`100κ log b ≤ c_{Q₁}`); moreover `0 < κ ≤ κ_*(b)`, so twisted end-block cylinders of width `κ`
are within the range of `prop:base-endblock(-char)`, and `6κ log b ≤ (6/100)c_{Q₁}`
(Subcase A: `N^{6κ} ≤ Q₁^{6/100}`). -/
theorem setup_constants (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) :
    cQ1 b ε ≤ 1 / 160000 ∧ cQ1 b ε ≤ (ε / 100) / 10 * Real.log b ∧
      100 * kappa b ε * Real.log b ≤ cQ1 b ε ∧ 0 < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε := by
  have hlog : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hc0 : 0 < cQ1 b ε := lt_min (by norm_num) (by positivity)
  have hc1 : cQ1 b ε ≤ 1 / 160000 := min_le_left _ _
  have hκ1 : kappa b ε ≤ cQ1 b ε / (100 * Real.log b) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hκ100 : 100 * kappa b ε * Real.log b ≤ cQ1 b ε := by
    have := mul_le_mul_of_nonneg_left hκ1 (by positivity : (0:ℝ) ≤ 100 * Real.log b)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  refine ⟨hc1, ?_, hκ100, ?_, ?_, ?_⟩
  · have := min_le_right (1 / 160000 : ℝ) ((ε / 100) * Real.log b / 10)
    unfold cQ1; linarith
  · unfold kappa
    exact lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  · unfold kappaStar
    refine le_min (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
    rw [le_div_iff₀ (by positivity)]
    have : kappa b ε * Real.log b ≤ 1 / 16000000 := by nlinarith
    nlinarith
  · linarith

/-- **Consequences of `(eq:Ws-bound)` used in `prop:high-full` Steps 2-3.**  With
`x = W_s/n_B` obeying `(eq:Ws-bound)` and `N = B^{n_B}`, in exponents of `B` per unit `n_B`:
`T₀^{32} ≤ N^{δ/2}` (`32·5R₀x ≤ δ/2`), `T₀^{200} ≤ N^δ` (`1000R₀x ≤ δ`),
`B^{KW_s} ≤ N^{ε/2}` (so `ε* = B^{KW_s}/B* ≤ N^{-ε/2}` when `B* ≥ N^ε`), and
`B^{JW_s} ≤ N^{δ₀}` ("only `A ≥ B^{JW_s}` is used", `A ≥ N^{δ₀}`). -/
theorem ws_bound_consequences (D : ℕ) (ε x : ℝ) (hε : 0 < ε) (hx : 0 ≤ x)
    (hx1 : x ≤ (ε / 100) / (1000 * ((cR0 D : ℝ) + 20)))
    (hx2 : x ≤ ε / (100 * ((cΓ D : ℝ) + cJ D + cK D + 2 * D * cH1 D + 20))) :
    32 * (5 * (cR0 D : ℝ) * x) ≤ (ε / 100) / 2 ∧ 200 * (5 * (cR0 D : ℝ) * x) ≤ ε / 100 ∧
      (cK D : ℝ) * x ≤ ε / 2 ∧ (cJ D : ℝ) * x ≤ ε / 10 := by
  have hR : (0 : ℝ) ≤ cR0 D := Nat.cast_nonneg _
  have hpos1 : (0 : ℝ) < 1000 * ((cR0 D : ℝ) + 20) := by positivity
  have hpos2 : (0 : ℝ) < 100 * ((cΓ D : ℝ) + cJ D + cK D + 2 * D * cH1 D + 20) := by positivity
  have h1 : x * (1000 * ((cR0 D : ℝ) + 20)) ≤ ε / 100 := by
    rwa [le_div_iff₀ hpos1] at hx1
  have h2 : x * (100 * ((cΓ D : ℝ) + cJ D + cK D + 2 * D * cH1 D + 20)) ≤ ε := by
    rwa [le_div_iff₀ hpos2] at hx2
  have hK : (0 : ℝ) ≤ cK D := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ cJ D := Nat.cast_nonneg _
  have hΓ : (0 : ℝ) ≤ cΓ D := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ 2 * D * cH1 D := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **`prop:high-full` Step 2, case (a) (well-factorable).**  Paper: "factor `λ = γ*η` at
`Q₀ = D₁'D₂'` with `D₁' = min(Q₀, AN^{-δ})`, `D₂' = Q₀/D₁'`, and dyadically subdivide
`d₁ ∼ D₁ ≤ D₁'`, `d₂ ∼ D₂ ≤ D₂'` ... In both cases `D₁/A ≤ N^{-δ}` and
`B/(D₁D₂²) ≥ N^ε`."  Box: `N^{δ₀} ≤ A ≤ N^{1/2} ≤ B`, `N/K ≤ AB` (`AB ≍ N`), `δ₀ = ε/10`,
`δ = ε/100`; the `≍`-constant `K` is absorbed once `K ≤ N^{99ε/100}`. -/
theorem step2_split_wf (N A B Q0 ε K : ℝ) (hN : 1 < N) (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (hA : N ^ (ε / 10) ≤ A) (hB : N ^ ((1 : ℝ) / 2) ≤ B) (hAB : N / K ≤ A * B)
    (hK : 0 < K) (hKN : K ≤ N ^ (99 / 100 * ε))
    (hQ1 : 1 ≤ Q0) (hQ : Q0 ≤ N ^ ((1 : ℝ) / 2 - ε)) :
    1 ≤ min Q0 (A * N ^ (-(ε / 100))) ∧ 1 ≤ Q0 / min Q0 (A * N ^ (-(ε / 100))) ∧
    min Q0 (A * N ^ (-(ε / 100))) * (Q0 / min Q0 (A * N ^ (-(ε / 100)))) = Q0 ∧
    ∀ D1 D2 : ℝ, 0 < D1 → D1 ≤ min Q0 (A * N ^ (-(ε / 100))) → 0 < D2 →
      D2 ≤ Q0 / min Q0 (A * N ^ (-(ε / 100))) →
      D1 / A ≤ N ^ (-(ε / 100)) ∧ N ^ ε ≤ B / (D1 * D2 ^ 2) := by
  have hN0 : 0 < N := by linarith
  set δ := ε / 100
  have hNd : 0 < N ^ δ := Real.rpow_pos_of_pos hN0 _
  have hA0 : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hA
  have hB0 : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hB
  have hNdA : N ^ δ ≤ A := le_trans (Real.rpow_le_rpow_of_exponent_le hN.le (by
    simp only [δ]; linarith)) hA
  have hAN1 : 1 ≤ A * N ^ (-δ) := by
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, one_le_div hNd]; exact hNdA
  set D1' := min Q0 (A * N ^ (-δ))
  have hD1'1 : 1 ≤ D1' := le_min hQ1 hAN1
  have hD1'0 : 0 < D1' := by linarith
  have hD1'Q : D1' ≤ Q0 := min_le_left _ _
  have hD2'1 : 1 ≤ Q0 / D1' := (one_le_div hD1'0).mpr hD1'Q
  refine ⟨hD1'1, hD2'1, mul_div_cancel₀ Q0 hD1'0.ne', ?_⟩
  intro D1 D2 hD10 hD1 hD20 hD2
  constructor
  · rw [div_le_iff₀ hA0]
    calc D1 ≤ D1' := hD1
      _ ≤ A * N ^ (-δ) := min_le_right _ _
      _ = N ^ (-δ) * A := by ring
  · rw [le_div_iff₀ (by positivity)]
    -- D1 D2² ≤ D1' (Q0/D1')² = Q0²/D1'
    have hprod : D1 * D2 ^ 2 ≤ Q0 ^ 2 / D1' := by
      have h1 : D1 * D2 ^ 2 ≤ D1' * (Q0 / D1') ^ 2 :=
        mul_le_mul hD1 (pow_le_pow_left₀ hD20.le hD2 2) (by positivity) hD1'0.le
      have h2 : D1' * (Q0 / D1') ^ 2 = Q0 ^ 2 / D1' := by field_simp
      linarith
    have hQ2 : Q0 ^ 2 ≤ N ^ (1 - 2 * ε) := by
      calc Q0 ^ 2 ≤ (N ^ ((1 : ℝ) / 2 - ε)) ^ 2 := pow_le_pow_left₀ (by linarith) hQ 2
        _ = N ^ (1 - 2 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
    by_cases hc : Q0 ≤ A * N ^ (-δ)
    · -- D1' = Q0
      have hD1'eq : D1' = Q0 := min_eq_left hc
      rw [hD1'eq] at hprod
      have : Q0 ^ 2 / Q0 = Q0 := by field_simp
      rw [this] at hprod
      calc N ^ ε * (D1 * D2 ^ 2) ≤ N ^ ε * Q0 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ N ^ ε * N ^ ((1 : ℝ) / 2 - ε) := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = N ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hN0]; ring_nf
        _ ≤ B := hB
    · push Not at hc
      have hD1'eq : D1' = A * N ^ (-δ) := min_eq_right hc.le
      rw [hD1'eq] at hprod
      -- N^ε · Q0² N^δ / A ≤ B  ⇐  N^{ε+δ} N^{1-2ε} K ≤ AB·... use AB ≥ N/K
      have hkey : N ^ ε * (Q0 ^ 2 / (A * N ^ (-δ))) ≤ B := by
        rw [Real.rpow_neg hN0.le]
        have e : N ^ ε * (Q0 ^ 2 / (A * (N ^ δ)⁻¹)) = N ^ ε * N ^ δ * Q0 ^ 2 / A := by
          field_simp
        rw [e, div_le_iff₀ hA0]
        have hNe : N ^ ε * N ^ δ * N ^ (1 - 2 * ε) * K ≤ N := by
          have : N ^ ε * N ^ δ * N ^ (1 - 2 * ε) = N ^ (1 - 99 / 100 * ε) := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; simp only [δ]; ring
          rw [this]
          calc N ^ (1 - 99 / 100 * ε) * K ≤ N ^ (1 - 99 / 100 * ε) * N ^ (99 / 100 * ε) :=
                mul_le_mul_of_nonneg_left hKN (by positivity)
            _ = N := by rw [← Real.rpow_add hN0]; ring_nf; exact Real.rpow_one N
        have hNK : N ≤ A * B * K := by rwa [div_le_iff₀ hK] at hAB
        calc N ^ ε * N ^ δ * Q0 ^ 2 ≤ N ^ ε * N ^ δ * N ^ (1 - 2 * ε) :=
              mul_le_mul_of_nonneg_left hQ2 (by positivity)
          _ ≤ B * A := by
              have := le_trans hNe hNK
              have hK' : 0 < K := hK
              nlinarith [Real.rpow_pos_of_pos hN0 ε, Real.rpow_pos_of_pos hN0 δ,
                Real.rpow_pos_of_pos hN0 (1 - 2 * ε)]
      calc N ^ ε * (D1 * D2 ^ 2) ≤ N ^ ε * (Q0 ^ 2 / (A * N ^ (-δ))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ B := hkey

/-- **`prop:high-full` Step 2, case (b) (unfactored moduli).**  Paper: "In (b), set
`(D₁,D₂) = (Q,1)` if `A ≥ QN^δ` and `(1,Q)` otherwise.  In both cases `D₁/A ≤ N^{-δ}` and
`B/(D₁D₂²) ≥ N^ε`."  Same box as `step2_split_wf`, `1 ≤ Q ≤ N^{1/3-ε}`. -/
theorem step2_split_unf (N A B Q ε K : ℝ) (hN : 1 < N) (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (hA : N ^ (ε / 10) ≤ A) (hB : N ^ ((1 : ℝ) / 2) ≤ B) (hAB : N / K ≤ A * B)
    (hK : 0 < K) (hKN : K ≤ N ^ (99 / 100 * ε))
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ N ^ ((1 : ℝ) / 3 - ε)) :
    let D1 := if Q * N ^ (ε / 100) ≤ A then Q else 1
    let D2 := if Q * N ^ (ε / 100) ≤ A then 1 else Q
    D1 / A ≤ N ^ (-(ε / 100)) ∧ N ^ ε ≤ B / (D1 * D2 ^ 2) := by
  intro D1 D2
  have hN0 : 0 < N := by linarith
  have hNd : 0 < N ^ (ε / 100) := Real.rpow_pos_of_pos hN0 _
  have hA0 : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hA
  have hQ0 : 0 < Q := by linarith
  by_cases hc : Q * N ^ (ε / 100) ≤ A
  · simp only [D1, D2, hc, ite_true]
    constructor
    · rw [div_le_iff₀ hA0, Real.rpow_neg hN0.le]
      have : Q ≤ A / N ^ (ε / 100) := (le_div_iff₀ hNd).mpr hc
      rw [div_eq_mul_inv] at this; linarith
    · rw [one_pow, mul_one, le_div_iff₀ hQ0]
      calc N ^ ε * Q ≤ N ^ ε * N ^ ((1 : ℝ) / 3 - ε) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = N ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hN0]; ring_nf
        _ ≤ N ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
        _ ≤ B := hB
  · simp only [D1, D2, hc, ite_false]
    push Not at hc
    constructor
    · rw [Real.rpow_neg hN0.le, one_div]
      apply inv_anti₀ hNd
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)) hA
    · rw [one_mul, le_div_iff₀ (by positivity)]
      have hQ3 : Q ^ 3 ≤ N ^ (1 - 3 * ε) := by
        calc Q ^ 3 ≤ (N ^ ((1 : ℝ) / 3 - ε)) ^ 3 := pow_le_pow_left₀ hQ0.le hQ 3
          _ = N ^ (1 - 3 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
      -- A · N^ε Q² < Q N^δ · N^ε Q² = N^{ε+δ} Q³ ≤ N^{1 - 2ε + δ} ≤ N/K ≤ AB
      have h1 : A * (N ^ ε * Q ^ 2) ≤ N ^ ε * N ^ (ε / 100) * Q ^ 3 := by
        have := mul_le_mul_of_nonneg_right hc.le (by positivity : 0 ≤ N ^ ε * Q ^ 2)
        nlinarith
      have h2 : N ^ ε * N ^ (ε / 100) * Q ^ 3 * K ≤ N := by
        have e : N ^ ε * N ^ (ε / 100) * N ^ (1 - 3 * ε) = N ^ (1 - 199 / 100 * ε) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
        have hK2 : K ≤ N ^ (199 / 100 * ε) :=
          le_trans hKN (Real.rpow_le_rpow_of_exponent_le hN.le (by nlinarith))
        calc N ^ ε * N ^ (ε / 100) * Q ^ 3 * K ≤ N ^ ε * N ^ (ε / 100) * N ^ (1 - 3 * ε) * K := by
              apply mul_le_mul_of_nonneg_right _ hK.le
              exact mul_le_mul_of_nonneg_left hQ3 (by positivity)
          _ ≤ N ^ (1 - 199 / 100 * ε) * N ^ (199 / 100 * ε) := by
              rw [e]; exact mul_le_mul_of_nonneg_left hK2 (by positivity)
          _ = N := by rw [← Real.rpow_add hN0]; ring_nf; exact Real.rpow_one N
      have hNK : N ≤ A * B * K := by rwa [div_le_iff₀ hK] at hAB
      have h3 : A * (N ^ ε * Q ^ 2) * K ≤ A * B * K := by nlinarith
      have h4 : A * (N ^ ε * Q ^ 2) ≤ A * B := le_of_mul_le_mul_right h3 hK
      nlinarith

/-- **`prop:high-full` Step 2, diagonal.**  "bounds the diagonal in `(D₁B)𝒮` by
`O(M₀²n^{C₃}(N²D₁/A + NQ²)) = O(M₀²n^{C₃}N^{2-min(δ,2ε)})`": given `D₁/A ≤ N^{-δ}` and
`Q ≤ N^{1/2-ε}`, `N²D₁/A + NQ² ≤ 2N^{2-min(δ,2ε)}`. -/
theorem step2_diagonal_exponent (N A D1 Q ε δ : ℝ) (hN : 1 < N) (hQ0 : 0 ≤ Q)
    (hD : D1 / A ≤ N ^ (-δ)) (hQ : Q ≤ N ^ ((1 : ℝ) / 2 - ε)) :
    N ^ 2 * D1 / A + N * Q ^ 2 ≤ 2 * N ^ (2 - min δ (2 * ε)) := by
  have hN0 : 0 < N := by linarith
  have h1 : N ^ 2 * D1 / A ≤ N ^ (2 - min δ (2 * ε)) := by
    rw [mul_div_assoc]
    calc N ^ 2 * (D1 / A) ≤ N ^ 2 * N ^ (-δ) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = N ^ (2 - δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; norm_num; ring_nf
      _ ≤ N ^ (2 - min δ (2 * ε)) :=
          Real.rpow_le_rpow_of_exponent_le hN.le (by linarith [min_le_left δ (2 * ε)])
  have h2 : N * Q ^ 2 ≤ N ^ (2 - min δ (2 * ε)) := by
    calc N * Q ^ 2 ≤ N * (N ^ ((1 : ℝ) / 2 - ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ 2) hN0.le
      _ = N ^ (2 - 2 * ε) := by
          have e1 : (N ^ ((1 : ℝ) / 2 - ε)) ^ 2 = N ^ (1 - 2 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
          rw [e1]
          calc N * N ^ (1 - 2 * ε) = N ^ (1 : ℝ) * N ^ (1 - 2 * ε) := by rw [Real.rpow_one]
            _ = N ^ (2 - 2 * ε) := by rw [← Real.rpow_add hN0]; ring_nf
      _ ≤ N ^ (2 - min δ (2 * ε)) :=
          Real.rpow_le_rpow_of_exponent_le hN.le (by linarith [min_le_right δ (2 * ε)])
  linarith

end DigitSums.H1.FullLevel

end
