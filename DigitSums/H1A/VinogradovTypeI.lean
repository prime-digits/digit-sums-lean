import Mathlib
import DigitSums.H1A.VinogradovTypeII
/-!
# Type I with the `log b` weight: Abel summation (Q9117 persist round, RESIDUAL item 2(b))

`abel_identity`, `abel_bound`: partial summation against a monotone nonnegative weight,
`‖Σ_{k<L} w(k+1) f(k+1)‖ ≤ 2 w(L) M` when every initial sum `Σ_{i<K} f(i+1)`, `K ≤ L`, has norm `≤ M`.
`log_column_bound`: `‖Σ_{b≤L} log b · e(bx)‖ ≤ 2 log L · M` under the same hypothesis on `e(bx)`.
`typeI_log_block`, `typeI_log_small_block`: the two dyadic Type I blocks of `VinogradovTypeII.lean`
with the `log b` weight, at the cost of the factor `2 log N`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ b ∈ Icc 1 K, g b = ∑ k ∈ range K, g (k + 1) := by
  have hI : Icc 1 K = Ico 1 (K + 1) := by ext a; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by rw [add_comm]

/-- Partial summation identity. -/
theorem abel_identity (w : ℕ → ℝ) (f : ℕ → ℂ) (L : ℕ) :
    ∑ k ∈ range L, ((w (k + 1) : ℝ) : ℂ) * f (k + 1) =
      ((w L : ℝ) : ℂ) * ∑ k ∈ range L, f (k + 1) -
        ∑ k ∈ range L, ((w (k + 1) - w k : ℝ) : ℂ) * ∑ i ∈ range k, f (i + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [sum_range_succ]
    rw [ih]
    push_cast
    ring

/-- Partial summation bound for a monotone nonnegative weight. -/
theorem abel_bound (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) (f : ℕ → ℂ) (L : ℕ) (M : ℝ)
    (hM : ∀ K ≤ L, ‖∑ i ∈ range K, f (i + 1)‖ ≤ M) :
    ‖∑ k ∈ range L, ((w (k + 1) : ℝ) : ℂ) * f (k + 1)‖ ≤ 2 * w L * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Nat.zero_le _))
  rw [abel_identity]
  have hwL : 0 ≤ w L := le_trans hw0 (hw (Nat.zero_le _))
  have h1 : ‖((w L : ℝ) : ℂ) * ∑ k ∈ range L, f (k + 1)‖ ≤ w L * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwL]
    exact mul_le_mul_of_nonneg_left (hM L le_rfl) hwL
  have h2 : ‖∑ k ∈ range L, ((w (k + 1) - w k : ℝ) : ℂ) * ∑ i ∈ range k, f (i + 1)‖ ≤
      (w L - w 0) * M := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k ∈ range L, ‖((w (k + 1) - w k : ℝ) : ℂ) * ∑ i ∈ range k, f (i + 1)‖
        ≤ ∑ k ∈ range L, (w (k + 1) - w k) * M := sum_le_sum fun k hk => by
          have hd : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr (hw (Nat.le_succ k))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (hM k (le_of_lt (mem_range.mp hk))) hd
      _ = (w L - w 0) * M := by rw [← sum_mul, sum_range_sub (fun k => w k)]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ w L * M + (w L - w 0) * M := add_le_add h1 h2
    _ ≤ 2 * w L * M := by nlinarith

theorem log_nat_monotone : Monotone (fun n : ℕ => Real.log n) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hab)

/-- **Abel summation for the `log b`-weighted linear column.** -/
theorem log_column_bound (L : ℕ) (x : ℝ) (M : ℝ)
    (hM : ∀ K ≤ L, ‖∑ b ∈ Icc 1 K, eC ((b : ℝ) * x)‖ ≤ M) :
    ‖∑ b ∈ Icc 1 L, ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x)‖ ≤ 2 * Real.log L * M := by
  rw [sum_Icc_one_eq_range (fun b : ℕ => ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x))]
  have h := abel_bound (fun n : ℕ => Real.log n) log_nat_monotone (by simp)
    (fun n : ℕ => eC ((n : ℝ) * x)) L M (fun K hK => by
      have := hM K hK
      rwa [sum_Icc_one_eq_range (fun b : ℕ => eC ((b : ℝ) * x))] at this)
  exact h

/-- **Type I block with `log b` weight, large `A`.** -/
theorem typeI_log_block (N A : ℕ) (hA : 1 ≤ A) (As : Finset ℕ) (hAs : As ⊆ Ico A (2 * A))
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℕ → ℂ) (C : ℝ) (hc : ∀ a, ‖c a‖ ≤ C) :
    ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
      2 * Real.log N * (C * ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (N / A : ℕ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hpt : ∀ a ∈ As,
      ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
        2 * Real.log N * Gf (N / A) θ a := by
    intro a ha
    have haA := (mem_Ico.mp (hAs ha)).1
    have hlen : N / a ≤ N / A := Nat.div_le_div_left haA (by omega)
    refine le_trans (log_column_bound (N / a) ((a : ℝ) * θ) (Gf (N / A) θ a) fun K hK => ?_) ?_
    · have hg := geom_Icc_bound K ((a : ℝ) * θ)
      have hKR : (K : ℝ) ≤ ((N / A : ℕ) : ℝ) := by exact_mod_cast le_trans hK hlen
      unfold Gf; split_ifs with hd
      · exact le_trans hg.1 hKR
      · exact le_min (le_trans hg.1 hKR) (hg.2 hd)
    · have hl : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N := log_nat_monotone (Nat.div_le_self N a)
      have := Gf_nonneg (N / A) θ a
      nlinarith
  have hsub : As ⊆ Icc 1 (2 * A) := fun a ha => by
    have := mem_Ico.mp (hAs ha); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hGsum : ∑ a ∈ Icc 1 (2 * A), Gf (N / A) θ a ≤
      ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (N / A : ℕ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    refine H1ASpacing.min_sum_dirichlet_gen θ a₀ v hv hcop happ (N / A : ℕ) (Nat.cast_nonneg _)
      (2 * A) (Gf (N / A) θ) ?_
    intro h _
    refine ⟨?_, fun hpos => ?_⟩
    · unfold Gf; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · unfold Gf; rw [if_neg hpos.ne']
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
  calc ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖
      ≤ ∑ a ∈ As, C * (2 * Real.log N * Gf (N / A) θ a) :=
        sum_le_sum fun a ha => mul_le_mul (hc a) (hpt a ha) (norm_nonneg _) hC
    _ ≤ ∑ a ∈ Icc 1 (2 * A), C * (2 * Real.log N * Gf (N / A) θ a) :=
        sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
          mul_nonneg hC (mul_nonneg (by positivity) (Gf_nonneg _ _ _))
    _ = 2 * Real.log N * (C * ∑ a ∈ Icc 1 (2 * A), Gf (N / A) θ a) := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun a _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGsum hC) (by positivity)

/-- **Type I block with `log b` weight, small `A`** (`4A ≤ v`). -/
theorem typeI_log_small_block (N A : ℕ) (As : Finset ℕ) (hAs : As ⊆ Ico A (2 * A))
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (h4A : 4 * A ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℕ → ℂ) (C : ℝ) (hc : ∀ a, ‖c a‖ ≤ C) :
    ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
      2 * Real.log N * (C * (4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hδ : (0 : ℝ) < 1 / (2 * v) := by positivity
  have hpos : ∀ a ∈ As, 1 ≤ a := by
    intro a ha
    have := mem_Ico.mp (hAs ha)
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at this
    · omega
  have hfar : ∀ a ∈ As, 1 / (2 * (v : ℝ)) ≤ distInt ((a : ℝ) * θ) := by
    intro a ha
    have h1 := hpos a ha; have h2 := mem_Ico.mp (hAs ha)
    have := dist_lower θ a₀ v hv hcop happ (a : ℤ) (by omega) (by simp; omega)
    simpa using this
  have hsep : ∀ a ∈ As, ∀ a' ∈ As, a ≠ a' →
      1 / (2 * (v : ℝ)) ≤ distInt ((a : ℝ) * θ - (a' : ℝ) * θ) := by
    intro a ha a' ha' hne
    have h1 := mem_Ico.mp (hAs ha); have h2 := mem_Ico.mp (hAs ha')
    have := dist_lower θ a₀ v hv hcop happ ((a : ℤ) - a') (by omega) (by omega)
    rw [show (a : ℝ) * θ - (a' : ℝ) * θ = (((a : ℤ) - a' : ℤ) : ℝ) * θ by push_cast; ring]
    exact this
  have hpt : ∀ a ∈ As,
      ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
        2 * Real.log N * (1 / (2 * distInt ((a : ℝ) * θ))) := by
    intro a ha
    have hd : 0 < distInt ((a : ℝ) * θ) := lt_of_lt_of_le hδ (hfar a ha)
    refine le_trans (log_column_bound (N / a) ((a : ℝ) * θ) _ fun K _ =>
      (geom_Icc_bound K ((a : ℝ) * θ)).2 hd.ne') ?_
    have hl : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N := log_nat_monotone (Nat.div_le_self N a)
    have : 0 ≤ 1 / (2 * distInt ((a : ℝ) * θ)) := by positivity
    nlinarith
  have hb := H1ASpacing.separated_sum_bound_far As (fun a => (a : ℝ) * θ)
    (fun a => 1 / (2 * distInt ((a : ℝ) * θ))) (1 / (2 * v)) hδ hfar
    (fun a _ hd => by
      rw [div_le_div_iff₀ (by positivity) hd]; linarith) hsep
  have hM : ⌊1 / (2 * (1 / (2 * (v : ℝ))))⌋₊ + 1 = v + 1 := by
    have : 1 / (2 * (1 / (2 * (v : ℝ)))) = v := by field_simp
    rw [this, Nat.floor_natCast]
  rw [hM] at hb
  have e2 : 2 / (1 / (2 * (v : ℝ))) = 4 * v := by field_simp; ring
  rw [e2, mul_zero, zero_add] at hb
  calc ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖
      ≤ ∑ a ∈ As, C * (2 * Real.log N * (1 / (2 * distInt ((a : ℝ) * θ)))) :=
        sum_le_sum fun a ha => mul_le_mul (hc a) (hpt a ha) (norm_nonneg _) hC
    _ = 2 * Real.log N * (C * ∑ a ∈ As, 1 / (2 * distInt ((a : ℝ) * θ))) := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun a _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC) (by positivity)

end

end H1AVinogradov

#print axioms H1AVinogradov.log_column_bound
#print axioms H1AVinogradov.typeI_log_block
#print axioms H1AVinogradov.typeI_log_small_block
