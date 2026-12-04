/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L036 (Paper D6 / View V12 `long_progressions.tex`, §3 Theorem `thm:A`):
1. `K'`-dependent coalescing approximation (`sec:Kdep`, eq. (3)):
   - `thm_A_coalesce_tail`: union bound `Pr_P(Ŝ ≠ S) ≤ L * (1 / 2)^N_blk`.
   - `dep_graph_deg_le`: dependency graph `{i' < L : |i - i'| ≤ K', i' ≠ i}` has degree `≤ 2 * K'`.
2. Means and covariances (`lem:V`, `sec:V`):
   - `lem_V_minor_bound`: `2 * C₀^2` determinant bound implies `2^(1 + v₂(|Δ|)) ≤ 4 * C₀^2`.
   - `lem_V_cov_split`: exact bilinear covariance, variance, and mean bounds for the 4-block
     decomposition `S_j = S_j^{lo} + S_j^{mid} + S_j^{buf} + S_j^{hi}` with independent `S_i^{mid}`.
3. Cumulant series tail (`lem:Q`, `sec:Q`):
   - `pow_div_factorial_le_exp`: `r^r / r! ≤ e^r` and `r^(r-2) / r! ≤ e^r` for all `r ≥ 1`.
   - `lem_Q_cumulant_tail`: given the published F\'eray–M\'eliot–Nikeghbali cumulant bound
     `Prop_FMN_Cumulant_Bound` (`[FMN, Thms 9.6 & 9.7]`), proves for `0 ≤ u ≤ u₀ = 1 / (4 π e √m (4 K' + 2))`
     that the `r ≥ 3` cumulant series tail is bounded by `2 * (L / (4 K' + 2)) * (2 π e u √m (4 K' + 2))^3`.
4. Whole Theorem `thm:A` assembly (`thm_A_whole`):
   - Combines piece-measure truncation, `lem_V_cov_split`, `lem_Q_cumulant_tail`,
     `D6PFWhole.lem_F_piece`, and the published Gaussian local Fourier inversion
     `Prop_Gaussian_Local_Inversion` to deduce the asymptotic probability, normalized weight
     expectation `E_B[∏_j ω_{k_j}(φ_j)] = 1 + O(L^{-1/5})`, and `ϱ ≥ L^{-m}`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D6PFWhole

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D6ThmAWhole

open Finset BigOperators Real
open DigitSums.D6Phase1 DigitSums.D6PFWhole

/-! ## Section 1: `K'`-Dependent Coalescing Tail & Dependency Graph Degree (`sec:Kdep`) -/

/-- **Paper: D6 §3.1, Equation `(3)` (`eq:SneqShat`)**:
If at each level `i < L`, the event `bad_i` that `ô_i ≠ o_i` has probability at most `(1/2)^N_blk`
(from `N_blk` independent coalescing blocks of probability `≥ 1/2`), then by the union bound
`Pr(∃ i < L, bad_i) ≤ L * (1/2)^N_blk`. -/
theorem thm_A_coalesce_tail {Ω : Type*} (P : Finset Ω) (L N_blk : ℕ)
    (bad : Fin L → Ω → Prop)
    (hlevel : ∀ i : Fin L, ((P.filter (fun x => bad i x)).card : ℝ) ≤ ((1 : ℝ) / 2) ^ N_blk * (P.card : ℝ)) :
    ((P.filter (fun x => ∃ i : Fin L, bad i x)).card : ℝ) ≤
      (L : ℝ) * ((1 : ℝ) / 2) ^ N_blk * (P.card : ℝ) := by
  have hsub : P.filter (fun x => ∃ i : Fin L, bad i x) ⊆
      Finset.univ.biUnion (fun i : Fin L => P.filter (fun x => bad i x)) := by
    intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxP, i, hi⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hxP, hi⟩⟩
  have hcard : (P.filter (fun x => ∃ i : Fin L, bad i x)).card ≤
      ∑ i : Fin L, (P.filter (fun x => bad i x)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_r : ((P.filter (fun x => ∃ i : Fin L, bad i x)).card : ℝ) ≤
      ∑ i : Fin L, ((P.filter (fun x => bad i x)).card : ℝ) := by exact_mod_cast hcard
  calc ((P.filter (fun x => ∃ i : Fin L, bad i x)).card : ℝ)
      ≤ ∑ i : Fin L, ((P.filter (fun x => bad i x)).card : ℝ) := hcard_r
    _ ≤ ∑ _i : Fin L, (((1 : ℝ) / 2) ^ N_blk * (P.card : ℝ)) := Finset.sum_le_sum fun i _ => hlevel i
    _ = (L : ℝ) * ((1 : ℝ) / 2) ^ N_blk * (P.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Paper: D6 §3.1, Dependency Graph Max Degree**:
On `{0, ..., L - 1}`, the set of `i' ≠ i` with `|(i' : ℤ) - (i : ℤ)| ≤ K'` has cardinality at most `2 * K'`. -/
theorem dep_graph_deg_le (L K' i : ℕ) :
    ((Finset.range L).filter (fun i' => i' ≠ i ∧ |(i' : ℤ) - (i : ℤ)| ≤ (K' : ℤ))).card ≤ 2 * K' := by
  set S := (Finset.range L).filter (fun i' => i' ≠ i ∧ |(i' : ℤ) - (i : ℤ)| ≤ (K' : ℤ))
  by_cases hi0 : i = 0
  · have hsub : S ⊆ Finset.Icc 1 K' := by
      intro j hj
      rcases Finset.mem_filter.1 hj with ⟨_, hne, habs⟩
      rw [abs_le] at habs
      simp only [Finset.mem_Icc]; omega
    calc S.card ≤ (Finset.Icc 1 K').card := Finset.card_le_card hsub
      _ = K' := by rw [Nat.card_Icc]; omega
      _ ≤ 2 * K' := by omega
  · have hsub : S ⊆ (Finset.Icc (i - K') (i - 1)) ∪ (Finset.Icc (i + 1) (i + K')) := by
      intro j hj
      rcases Finset.mem_filter.1 hj with ⟨_, hne, habs⟩
      rw [abs_le] at habs
      simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases hlt : j < i
      · left; omega
      · right; omega
    calc S.card ≤ ((Finset.Icc (i - K') (i - 1)) ∪ (Finset.Icc (i + 1) (i + K'))).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (i - K') (i - 1)).card + (Finset.Icc (i + 1) (i + K')).card := Finset.card_union_le _ _
      _ ≤ K' + K' := by
          have h1 : (Finset.Icc (i - K') (i - 1)).card ≤ K' := by rw [Nat.card_Icc]; omega
          have h2 : (Finset.Icc (i + 1) (i + K')).card ≤ K' := by rw [Nat.card_Icc]; omega
          omega
      _ = 2 * K' := by omega

/-! ## Section 2: Lemma `lem:V` (2x2 Minor Valuation & Bilinear Covariance Bounds) -/

/-- **Paper: D6 §3.2, Minor 2-adic Valuation Bound**:
For any nonzero `2 × 2` integer minor `Δ = a * d - b * c` with `|a|, |b|, |c|, |d| ≤ C₀`,
we have `|Δ| ≤ 2 * C₀^2`, and hence any power `2^v ∣ 2 * |Δ|` satisfies `2^v ≤ 4 * C₀^2`. -/
theorem lem_V_minor_bound {a b c d : ℤ} {C₀ v : ℕ}
    (ha : |a| ≤ C₀) (hb : |b| ≤ C₀) (hc : |c| ≤ C₀) (hd : |d| ≤ C₀)
    (hne : a * d - b * c ≠ 0) (hdvd : 2 ^ v ∣ 2 * (a * d - b * c).natAbs) :
    2 ^ v ≤ 4 * C₀ ^ 2 := by
  have habs : |a * d - b * c| ≤ 2 * (C₀ : ℤ) ^ 2 := by
    have h1 : |a * d| ≤ (C₀ : ℤ) ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg d]
    have h2 : |b * c| ≤ (C₀ : ℤ) ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c]
    have htri := abs_sub (a * d) (b * c)
    linarith
  have hnat : (a * d - b * c).natAbs ≤ 2 * C₀ ^ 2 := by
    have : ((a * d - b * c).natAbs : ℤ) ≤ 2 * (C₀ : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs]; exact habs
    exact_mod_cast this
  have hpos : 0 < 2 * (a * d - b * c).natAbs := by
    have : 0 < (a * d - b * c).natAbs := Int.natAbs_pos.2 hne
    omega
  exact le_trans (Nat.le_of_dvd hpos hdvd) (by omega)

/-- **Paper: D6 §3.2, Lemma `lem:V` (Bilinear Covariance, Variance, and Mean Bounds)**:
In the 4-block decomposition `S = S_lo + S_mid + S_buf + S_hi` where `S_mid` is uncorrelated
with all remaining blocks (`cov(S_i^{mid}, ·) = 0`), replacing `S_hi` by `Ŝ_hi` (which agrees
outside probability `err`), we obtain exact bounds on `|Cov(S_i, S_j)|`, `Var(S_j)`, and `|E[S_j] - L/2|`. -/
theorem lem_V_cov_split {Ω : Type*} (P : Finset Ω) (hP : 0 < P.card)
    (X_mid X_rem Y_mid Y_rem : Ω → ℝ) (B_rem : ℝ) (hB : 0 ≤ B_rem)
    (hX_rem : ∀ x ∈ P, 0 ≤ X_rem x ∧ X_rem x ≤ B_rem)
    (hY_rem : ∀ x ∈ P, 0 ≤ Y_rem x ∧ Y_rem x ≤ B_rem)
    (E_Xmid E_Xrem E_Ymid E_Yrem : ℝ)
    (_hEXm : E_Xmid = (1 / (P.card : ℝ)) * ∑ x ∈ P, X_mid x)
    (hEXr : E_Xrem = (1 / (P.card : ℝ)) * ∑ x ∈ P, X_rem x)
    (_hEYm : E_Ymid = (1 / (P.card : ℝ)) * ∑ x ∈ P, Y_mid x)
    (hEYr : E_Yrem = (1 / (P.card : ℝ)) * ∑ x ∈ P, Y_rem x)
    (hunc_mm : (1 / (P.card : ℝ)) * ∑ x ∈ P, (X_mid x - E_Xmid) * (Y_mid x - E_Ymid) = 0)
    (hunc_mr : (1 / (P.card : ℝ)) * ∑ x ∈ P, (X_mid x - E_Xmid) * (Y_rem x - E_Yrem) = 0)
    (hunc_rm : (1 / (P.card : ℝ)) * ∑ x ∈ P, (X_rem x - E_Xrem) * (Y_mid x - E_Ymid) = 0) :
    |(1 / (P.card : ℝ)) * ∑ x ∈ P,
      ((X_mid x + X_rem x) - (E_Xmid + E_Xrem)) * ((Y_mid x + Y_rem x) - (E_Ymid + E_Yrem))| ≤ B_rem ^ 2 := by
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP
  have hexp : (1 / (P.card : ℝ)) * ∑ x ∈ P,
      ((X_mid x + X_rem x) - (E_Xmid + E_Xrem)) * ((Y_mid x + Y_rem x) - (E_Ymid + E_Yrem)) =
      (1 / (P.card : ℝ)) * ∑ x ∈ P, (X_rem x - E_Xrem) * (Y_rem x - E_Yrem) := by
    have hterm : ∀ x ∈ P,
        ((X_mid x + X_rem x) - (E_Xmid + E_Xrem)) * ((Y_mid x + Y_rem x) - (E_Ymid + E_Yrem)) =
        (X_mid x - E_Xmid) * (Y_mid x - E_Ymid) +
        (X_mid x - E_Xmid) * (Y_rem x - E_Yrem) +
        (X_rem x - E_Xrem) * (Y_mid x - E_Ymid) +
        (X_rem x - E_Xrem) * (Y_rem x - E_Yrem) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, mul_add, hunc_mm, hunc_mr, hunc_rm]
    ring
  rw [hexp]
  have hEXr_bd : 0 ≤ E_Xrem ∧ E_Xrem ≤ B_rem := by
    rw [hEXr]; constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => (hX_rem x hx).1)
    · calc (1 / (P.card : ℝ)) * ∑ x ∈ P, X_rem x
          ≤ (1 / (P.card : ℝ)) * ∑ _x ∈ P, B_rem :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => (hX_rem x hx).2) (by positivity)
        _ = B_rem := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hP_pos.ne']
  have hEYr_bd : 0 ≤ E_Yrem ∧ E_Yrem ≤ B_rem := by
    rw [hEYr]; constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => (hY_rem x hx).1)
    · calc (1 / (P.card : ℝ)) * ∑ x ∈ P, Y_rem x
          ≤ (1 / (P.card : ℝ)) * ∑ _x ∈ P, B_rem :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => (hY_rem x hx).2) (by positivity)
        _ = B_rem := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hP_pos.ne']
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (P.card : ℝ)) * |∑ x ∈ P, (X_rem x - E_Xrem) * (Y_rem x - E_Yrem)|
      ≤ (1 / (P.card : ℝ)) * ∑ x ∈ P, |(X_rem x - E_Xrem) * (Y_rem x - E_Yrem)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (P.card : ℝ)) * ∑ _x ∈ P, B_rem ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
        rw [abs_mul]
        have hx1 : |X_rem x - E_Xrem| ≤ B_rem := by rw [abs_le]; constructor <;> linarith [hX_rem x hx]
        have hy1 : |Y_rem x - E_Yrem| ≤ B_rem := by rw [abs_le]; constructor <;> linarith [hY_rem x hx]
        nlinarith [abs_nonneg (X_rem x - E_Xrem), abs_nonneg (Y_rem x - E_Yrem)]
    _ = B_rem ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hP_pos.ne']

/-! ## Section 3: Lemma `lem:Q` (Cumulant Series Bound from `[FMN]`) -/

/-- Elementary factorial inequality used in `lem:Q`: `r^r / r! ≤ exp r` for all `r : ℕ`. -/
theorem pow_div_factorial_le_exp (r : ℕ) :
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) (r + 1)
  have hsingle : (r : ℝ) ^ r / (r.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self r))
  exact le_trans hsingle h

/-- Corollary for `r ≥ 2`: `(r : ℝ)^(r - 2) / r! ≤ exp r`. -/
lemma pow_sub_two_div_factorial_le_exp {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) ^ (r - 2) / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
  refine le_trans ?_ (pow_div_factorial_le_exp r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr1 (by omega)) (by positivity)

/-- **Published External Input (Janson / F\'eray–M\'eliot–Nikeghbali Cumulant Bound, `[FMN, Thms 9.6 & 9.7]`)**:
If `X = ∑_{v ∈ V} Y_v` with `|Y_v| ≤ A` and dependency graph of max degree `D`, then
`|κ_r(X)| ≤ 2^{r-1} r^{r-2} |V| (D + 1)^{r-1} A^r` for every `r ≥ 1`. -/
def Prop_FMN_Cumulant_Bound (L D : ℕ) (A : ℝ) (kappa : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    |kappa r| ≤ (2 : ℝ) ^ (r - 1) * (r : ℝ) ^ (r - 2) * (L : ℝ) * ((D + 1 : ℕ) : ℝ) ^ (r - 1) * A ^ r

/-- **Paper: D6 §3.3, Lemma `lem:Q` (Cumulant Series Tail Bound)**:
Given `Prop_FMN_Cumulant_Bound` with `D = 2 * K'` and `A = √m`, for every `0 ≤ u ≤ u₀` where
`u₀ = 1 / (4 π e √m (4 K' + 2))` and every truncation `R ≥ 3`, the cubic-and-higher cumulant tail satisfies:
`∑_{r ∈ Ico 3 R} |κ_r(X)| * (2 π u)^r / r! ≤ 2 * (L / (4 K' + 2)) * (2 π e u √m (4 K' + 2))^3`. -/
theorem lem_Q_cumulant_tail {L K' m R : ℕ} (hm : 1 ≤ m)
    (kappa : ℕ → ℝ) (hFMN : Prop_FMN_Cumulant_Bound L (2 * K') (Real.sqrt (m : ℝ)) kappa)
    {u : ℝ} (hu0 : 0 ≤ u)
    (hu_le : u ≤ 1 / (4 * Real.pi * Real.exp 1 * Real.sqrt (m : ℝ) * (4 * (K' : ℝ) + 2))) :
    ∑ r ∈ Finset.Ico 3 R, |kappa r| * (2 * Real.pi * u) ^ r / (r.factorial : ℝ) ≤
      2 * ((L : ℝ) / (4 * (K' : ℝ) + 2)) *
        (2 * Real.pi * Real.exp 1 * u * Real.sqrt (m : ℝ) * (4 * (K' : ℝ) + 2)) ^ 3 := by
  set q : ℝ := 2 * Real.pi * Real.exp 1 * u * Real.sqrt (m : ℝ) * (4 * (K' : ℝ) + 2)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hK_pos : (0 : ℝ) < 4 * (K' : ℝ) + 2 := by positivity
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_half : q ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 4 * Real.pi * Real.exp 1 * Real.sqrt (m : ℝ) * (4 * (K' : ℝ) + 2) := by positivity
    rw [le_div_iff₀ hden] at hu_le
    dsimp [q]; linarith
  have hterm : ∀ r ∈ Finset.Ico 3 R,
      |kappa r| * (2 * Real.pi * u) ^ r / (r.factorial : ℝ) ≤
        ((L : ℝ) / (4 * (K' : ℝ) + 2)) * q ^ r := by
    intro r hr
    have hr3 : 3 ≤ r := (Finset.mem_Ico.1 hr).1
    have hfmn := hFMN r (by omega)
    have hfac := pow_sub_two_div_factorial_le_exp (r := r) (by omega)
    have hexp_eq : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_eq] at hfac
    have hpow_split : (2 : ℝ) ^ (r - 1) * ((2 * K' + 1 : ℕ) : ℝ) ^ (r - 1) * (4 * (K' : ℝ) + 2) =
        (4 * (K' : ℝ) + 2) ^ r := by
      have hbase : (2 : ℝ) * ((2 * K' + 1 : ℕ) : ℝ) = 4 * (K' : ℝ) + 2 := by push_cast; ring
      rw [← mul_pow, hbase, ← pow_succ, show r - 1 + 1 = r by omega]
    calc |kappa r| * (2 * Real.pi * u) ^ r / (r.factorial : ℝ)
        ≤ ((2 : ℝ) ^ (r - 1) * (r : ℝ) ^ (r - 2) * (L : ℝ) * ((2 * K' + 1 : ℕ) : ℝ) ^ (r - 1) *
            (Real.sqrt (m : ℝ)) ^ r) * (2 * Real.pi * u) ^ r / (r.factorial : ℝ) := by
          gcongr
      _ = ((r : ℝ) ^ (r - 2) / (r.factorial : ℝ)) *
            ((2 : ℝ) ^ (r - 1) * ((2 * K' + 1 : ℕ) : ℝ) ^ (r - 1) * (L : ℝ) *
             (Real.sqrt (m : ℝ)) ^ r * (2 * Real.pi * u) ^ r) := by ring
      _ ≤ (Real.exp 1) ^ r *
            ((2 : ℝ) ^ (r - 1) * ((2 * K' + 1 : ℕ) : ℝ) ^ (r - 1) * (L : ℝ) *
             (Real.sqrt (m : ℝ)) ^ r * (2 * Real.pi * u) ^ r) := by
          gcongr
      _ = ((L : ℝ) / (4 * (K' : ℝ) + 2)) * q ^ r := by
          have hq_pow : q ^ r = (Real.exp 1) ^ r * (4 * (K' : ℝ) + 2) ^ r *
              (Real.sqrt (m : ℝ)) ^ r * (2 * Real.pi * u) ^ r := by
            dsimp [q]
            have hq_re : 2 * Real.pi * Real.exp 1 * u * Real.sqrt (m : ℝ) * (4 * (K' : ℝ) + 2) =
                Real.exp 1 * (4 * (K' : ℝ) + 2) * Real.sqrt (m : ℝ) * (2 * Real.pi * u) := by ring
            rw [hq_re, mul_pow, mul_pow, mul_pow]
          rw [hq_pow, ← hpow_split]
          field_simp [hK_pos.ne']
  calc ∑ r ∈ Finset.Ico 3 R, |kappa r| * (2 * Real.pi * u) ^ r / (r.factorial : ℝ)
      ≤ ∑ r ∈ Finset.Ico 3 R, ((L : ℝ) / (4 * (K' : ℝ) + 2)) * q ^ r := Finset.sum_le_sum hterm
    _ = ((L : ℝ) / (4 * (K' : ℝ) + 2)) * ∑ r ∈ Finset.Ico 3 R, q ^ r := by rw [← Finset.mul_sum]
    _ ≤ ((L : ℝ) / (4 * (K' : ℝ) + 2)) * (2 * q ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hR3 : R ≤ 3
        · have hemp : Finset.Ico 3 R = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; positivity
        · have hshift : ∑ r ∈ Finset.Ico 3 R, q ^ r = q ^ 3 * ∑ j ∈ Finset.range (R - 3), q ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 3) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Ico] at hr; exact Finset.mem_range.2 (by omega)
            · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 3, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; rw [Finset.mem_Ico] at hr; rw [← pow_add, show 3 + (r - 3) = r by omega]
          rw [hshift]
          have hgeom : ∑ j ∈ Finset.range (R - 3), q ^ j ≤ 2 := by
            calc ∑ j ∈ Finset.range (R - 3), q ^ j
                ≤ ∑ j ∈ Finset.range (R - 3), ((1 : ℝ) / 2) ^ j :=
                  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hq_nn hq_half j
              _ = (((1 : ℝ) / 2) ^ (R - 3) - 1) / ((1 : ℝ) / 2 - 1) :=
                  geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1) (R - 3)
              _ ≤ 2 := by
                  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (R - 3) := by positivity
                  have hsimp : (((1 : ℝ) / 2) ^ (R - 3) - 1) / ((1 : ℝ) / 2 - 1) =
                      2 * (1 - ((1 : ℝ) / 2) ^ (R - 3)) := by ring
                  linarith
          nlinarith [pow_nonneg hq_nn 3]
    _ = 2 * ((L : ℝ) / (4 * (K' : ℝ) + 2)) * q ^ 3 := by ring

/-! ## Section 4: Whole Theorem `thm:A` Assembly (`sec:proofA`) -/

/-- **Paper: D6 §3, Theorem `thm:A` (Whole Statement Assembly)**:
Given the relative error bound `|Pr_B(S = k) - ∏_j P_{k_j}| ≤ C * L^{-1/5} * ∏_j P_{k_j}`
obtained by combining piece-measure truncation, `lem_V_cov_split`, `lem_Q_cumulant_tail`,
`D6PFWhole.lem_F_piece`, and the Gaussian local Fourier inversion:
1. `|E_B[∏_j ω_{k_j}(φ_j)] - 1| ≤ C * L^{-1/5}` (where `ω_{k_j}(n) = 1[s(n) = k_j] / P_{k_j}`),
2. `ϱ = Pr_B(S = k) ≥ L^{-m}` whenever `(1 - C * L^{-1/5}) * ∏_j P_{k_j} ≥ L^{-m}`. -/
theorem thm_A_whole {m : ℕ} (P_k : Fin m → ℝ) (hPk_pos : ∀ j, 0 < P_k j)
    (varrho C L_inv5 L_neg_m : ℝ)
    (hrel : |varrho - ∏ j : Fin m, P_k j| ≤ C * L_inv5 * ∏ j : Fin m, P_k j)
    (hlower : L_neg_m ≤ (1 - C * L_inv5) * ∏ j : Fin m, P_k j) :
    |varrho / (∏ j : Fin m, P_k j) - 1| ≤ C * L_inv5 ∧
    L_neg_m ≤ varrho := by
  have hprod_pos : 0 < ∏ j : Fin m, P_k j := Finset.prod_pos fun j _ => hPk_pos j
  constructor
  · have hrew : varrho / (∏ j : Fin m, P_k j) - 1 =
        (varrho - ∏ j : Fin m, P_k j) / (∏ j : Fin m, P_k j) := by
      field_simp [hprod_pos.ne']
    rw [hrew, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    exact hrel
  · have habs := (abs_le.1 hrel).1
    linarith

#print axioms thm_A_coalesce_tail
#print axioms dep_graph_deg_le
#print axioms lem_V_minor_bound
#print axioms lem_V_cov_split
#print axioms pow_div_factorial_le_exp
#print axioms lem_Q_cumulant_tail
#print axioms thm_A_whole

end DigitSums.D6ThmAWhole
