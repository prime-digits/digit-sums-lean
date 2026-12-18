import Mathlib
import DigitSums.H1A.VinogradovTypeII
/-!
# Progression columns (Q9117 persist round; first brick of RESIDUAL item 2(e))

`typeI_prog_block`: the dyadic Type I block over such columns, with the Dirichlet approximation
for `α₁ = Qθ`.
`prog_column_bound`: for `Q ≥ 1`, `‖Σ_{b < B, b ≡ r (mod Q)} e(bx)‖ ≤ B/Q + 1`, and
`≤ 1/(2‖Qx‖)` when `‖Qx‖ ≠ 0`. This is the Type I column of Vaughan's identity on the progression
`m ≡ s (mod Q)` (with `b ≡ s a⁻¹`), the input to the "both denominators large" branch of the
one-letter estimate (frozen ll. 830–837, frequency `α₁ = Qθ`).
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

theorem prog_filter_eq (B Q r : ℕ) (hQ : 1 ≤ Q) (hr : r < Q) (hrB : r < B) :
    (range B).filter (fun b => b % Q = r) =
      (range ((B - r - 1) / Q + 1)).image (fun t => r + t * Q) := by
  ext b
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hb, hmod⟩
    refine ⟨b / Q, ?_, ?_⟩
    · have hdm := Nat.mod_add_div b Q
      rw [hmod] at hdm
      have : b / Q * Q ≤ B - r - 1 := by rw [mul_comm]; omega
      have := (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    · have hdm := Nat.mod_add_div b Q
      rw [hmod] at hdm
      rw [mul_comm]; exact hdm
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ≤ (B - r - 1) / Q := by omega
    have := (Nat.le_div_iff_mul_le (by omega)).mp ht'
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- **Progression column bound.** -/
theorem prog_column_bound (B Q r : ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    ‖∑ b ∈ (range B).filter (fun b => b % Q = r % Q), eC ((b : ℝ) * x)‖ ≤ ((B / Q : ℕ) : ℝ) + 1 ∧
      (distInt ((Q : ℝ) * x) ≠ 0 →
        ‖∑ b ∈ (range B).filter (fun b => b % Q = r % Q), eC ((b : ℝ) * x)‖ ≤
          1 / (2 * distInt ((Q : ℝ) * x))) := by
  set r' := r % Q with hr'def
  have hr' : r' < Q := Nat.mod_lt _ (by omega)
  by_cases hrB : r' < B
  · rw [prog_filter_eq B Q r' hQ hr' hrB]
    have hinj : ∀ t ∈ range ((B - r' - 1) / Q + 1), ∀ t' ∈ range ((B - r' - 1) / Q + 1),
        r' + t * Q = r' + t' * Q → t = t' := fun t _ t' _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
    rw [sum_image hinj]
    set M := (B - r' - 1) / Q + 1
    have hfac : ∑ t ∈ range M, eC (((r' + t * Q : ℕ) : ℝ) * x) =
        eC ((r' : ℝ) * x) * ∑ t ∈ range M, eC ((t : ℝ) * ((Q : ℝ) * x)) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← eC_add]; congr 1; push_cast; ring
    rw [hfac, norm_mul, eC_norm, one_mul]
    have hg := geom_sum_eC_bound M ((Q : ℝ) * x)
    refine ⟨le_trans hg.1 ?_, hg.2⟩
    have : M ≤ B / Q + 1 := by
      have := Nat.div_le_div_right (c := Q) (show B - r' - 1 ≤ B by omega)
      omega
    exact_mod_cast this
  · have hempty : (range B).filter (fun b => b % Q = r') = ∅ := by
      ext b
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hb hmod
      have := Nat.mod_le b Q
      omega
    rw [hempty, sum_empty, norm_zero]
    exact ⟨by positivity, fun hd => by
      have := H1ASpacing.distInt_nonneg ((Q : ℝ) * x); positivity⟩

/-- **Type I block on a progression.** Columns `b < B_a`, `b ≡ r_a (mod Q)`, `B_a ≤ N/a`, frequency
`a·θ`; the Dirichlet approximation is for `α₁ = Qθ`. -/
theorem typeI_prog_block (N A Q : ℕ) (hA : 1 ≤ A) (hQ : 1 ≤ Q) (As : Finset ℕ)
    (hAs : As ⊆ Ico A (2 * A)) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |(Q : ℝ) * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℕ → ℂ) (C : ℝ) (hc : ∀ a, ‖c a‖ ≤ C)
    (r Bf : ℕ → ℕ) (hB : ∀ a ∈ As, Bf a ≤ N / a) :
    ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ (range (Bf a)).filter (fun b => b % Q = r a % Q), eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
      C * ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * ((N / A / Q + 1 : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  set K : ℕ := N / A / Q + 1
  have hpt : ∀ a ∈ As,
      ‖∑ b ∈ (range (Bf a)).filter (fun b => b % Q = r a % Q), eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
        Gf K ((Q : ℝ) * θ) a := by
    intro a ha
    have haA := (mem_Ico.mp (hAs ha)).1
    have hlen : Bf a / Q + 1 ≤ K := by
      have h1 : Bf a ≤ N / A := le_trans (hB a ha) (Nat.div_le_div_left haA (by omega))
      have := Nat.div_le_div_right (c := Q) h1
      omega
    have hlenR : ((Bf a / Q : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hlen
    have hg := prog_column_bound (Bf a) Q (r a) hQ ((a : ℝ) * θ)
    have hrw : (Q : ℝ) * ((a : ℝ) * θ) = (a : ℝ) * ((Q : ℝ) * θ) := by ring
    rw [hrw] at hg
    unfold Gf; split_ifs with hd
    · exact le_trans hg.1 hlenR
    · exact le_min (le_trans hg.1 hlenR) (hg.2 hd)
  have hsub : As ⊆ Icc 1 (2 * A) := fun a ha => by
    have := mem_Ico.mp (hAs ha); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hGsum : ∑ a ∈ Icc 1 (2 * A), Gf K ((Q : ℝ) * θ) a ≤
      ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (K : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    refine H1ASpacing.min_sum_dirichlet_gen ((Q : ℝ) * θ) a₀ v hv hcop happ (K : ℝ)
      (Nat.cast_nonneg _) (2 * A) (Gf K ((Q : ℝ) * θ)) ?_
    intro h _
    refine ⟨?_, fun hpos => ?_⟩
    · unfold Gf; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · unfold Gf; rw [if_neg hpos.ne']
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
  calc ∑ a ∈ As, ‖c a‖ *
        ‖∑ b ∈ (range (Bf a)).filter (fun b => b % Q = r a % Q), eC ((b : ℝ) * ((a : ℝ) * θ))‖
      ≤ ∑ a ∈ As, C * Gf K ((Q : ℝ) * θ) a :=
        sum_le_sum fun a ha => mul_le_mul (hc a) (hpt a ha) (norm_nonneg _) hC
    _ ≤ ∑ a ∈ Icc 1 (2 * A), C * Gf K ((Q : ℝ) * θ) a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => mul_nonneg hC (Gf_nonneg _ _ _)
    _ = C * ∑ a ∈ Icc 1 (2 * A), Gf K ((Q : ℝ) * θ) a := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hGsum hC

end

end H1AVinogradov

#print axioms H1AVinogradov.prog_column_bound
#print axioms H1AVinogradov.typeI_prog_block
