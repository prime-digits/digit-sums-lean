import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.IntervalFourier

/-!
# Finite Fourier expansion of the indicator of a convex set of naturals (node for `thm:quarter`)

For `M ≥ 2` and any predicate `P` on `ℕ` that is convex (if `a ≤ b ≤ c` and `P a`, `P c`
then `P b`), the indicator of `P` on `[0, M)` has a finite Fourier expansion modulo `M` whose
`k`-th coefficient is bounded by `cstar M k` **independently of `P`**, and
`Σ_{k<M} cstar M k ≤ 2 + log M`.

This is the uniform form of `interval_fourier` used to separate the `q,z`-dependent and the
`x`-dependent `w`-intervals in `thm:quarter` (steps (a), (b) of `status/RESIDUAL.md`).

Rigor: [Formal] (Lean, fully proved).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace IntervalConvexAux

/-- Uniform bound for the `k`-th Fourier coefficient of an interval indicator modulo `M`. -/
def cstar (M k : ℕ) : ℝ := if k = 0 then 1 else 1 / (2 * ((min k (M - k) : ℕ) : ℝ))

lemma cstar_nonneg (M k : ℕ) : 0 ≤ cstar M k := by
  unfold cstar; split_ifs <;> positivity

lemma cstar_pos (M k : ℕ) (hk : k < M) : 0 < cstar M k := by
  unfold cstar
  split_ifs with h
  · norm_num
  · have : (1 : ℝ) ≤ ((min k (M - k) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ min k (M - k))
    positivity

lemma cstar_sum (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.range M, cstar M k ≤ 2 + Real.log M := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
  have h1 : ∑ k ∈ Finset.Ico (0 + 1) M, cstar M k
      = ∑ k ∈ Finset.Ico 1 M, 1 / (2 * (min k (M - k) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    unfold cstar
    rw [if_neg (by omega)]
  rw [h1]
  have h2 := IntervalFourierAux.sum_min_le M hM
  have h0 : cstar M 0 = 1 := by unfold cstar; simp
  rw [h0]
  linarith

end IntervalConvexAux

open IntervalConvexAux in
/-- Uniform finite Fourier expansion of the indicator of a convex set of naturals on `[0, M)`. -/
theorem interval_convex_fourier (M : ℕ) (hM : 2 ≤ M) (P : ℕ → Prop) [DecidablePred P]
    (hconv : ∀ a b c : ℕ, a ≤ b → b ≤ c → P a → P c → P b) :
    ∃ c : ℕ → ℂ,
      (∀ w : ℕ, w < M →
        (if P w then (1 : ℂ) else 0) = ∑ k ∈ Finset.range M, c k * Spec.e ((k : ℝ) * w / M)) ∧
      (∀ k : ℕ, k < M → ‖c k‖ ≤ cstar M k) := by
  set S := (Finset.range M).filter P with hSdef
  by_cases hS : S.Nonempty
  · set L := S.min' hS with hL
    set U := S.max' hS with hU
    have hLmem : L ∈ S := Finset.min'_mem S hS
    have hUmem : U ∈ S := Finset.max'_mem S hS
    have hLU : L ≤ U := Finset.min'_le S U hUmem
    have hUM : U < M := by
      have := (Finset.mem_filter.1 hUmem).1
      exact Finset.mem_range.1 this
    have hPL : P L := (Finset.mem_filter.1 hLmem).2
    have hPU : P U := (Finset.mem_filter.1 hUmem).2
    obtain ⟨C0, hIF⟩ := interval_fourier
    obtain ⟨hid, -⟩ := hIF M L U hM hLU hUM
    refine ⟨fun k => (1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M)), ?_, ?_⟩
    · intro w hw
      rw [← hid w hw]
      by_cases hP : P w
      · have hwS : w ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hw, hP⟩
        have h1 : L ≤ w := Finset.min'_le S w hwS
        have h2 : w ≤ U := Finset.le_max' S w hwS
        rw [if_pos hP, if_pos ⟨h1, h2⟩]
      · rw [if_neg hP, if_neg]
        rintro ⟨h1, h2⟩
        exact hP (hconv L w U h1 h2 hPL hPU)
    · intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hk1
      · subst h0
        have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have he : ∀ y ∈ Finset.Icc L U, Spec.e (-(((0 : ℕ) : ℝ) * y / M)) = 1 := by
          intro y _
          unfold Spec.e; simp
        show ‖(1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-(((0 : ℕ) : ℝ) * y / M))‖ ≤ _
        rw [Finset.sum_congr rfl he]
        unfold cstar
        rw [if_pos rfl]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        rw [norm_mul, norm_div, norm_one]
        have hcard : ((U + 1 - L : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : U + 1 - L ≤ M)
        rw [Complex.norm_natCast, Complex.norm_natCast]
        rw [div_mul_eq_mul_div, one_mul, div_le_one hM0]
        exact hcard
      · unfold cstar
        rw [if_neg (by omega)]
        exact IntervalFourierAux.c_norm M L U k hk1 hk hLU
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro w hw
      have hP : ¬ P w := by
        intro hP
        exact hS ⟨w, Finset.mem_filter.2 ⟨Finset.mem_range.2 hw, hP⟩⟩
      rw [if_neg hP]
      simp
    · intro k _
      simpa using cstar_nonneg M k

end DigitSums.H1
