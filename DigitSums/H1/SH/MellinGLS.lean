import DigitSums.H1.SH.MellinGArith

/-!
# The large sieve summed dyadically in `t` with a decaying weight (Q13191, R1, step 3)

`ls_block_w`: with `φ(t) ≤ min(1, B/(1+|t|))`, the weighted sum
`∑_{r ≤ R0, (r,s)=1} φ(r)^{-1} ∑*_χ ∑_ψ ∫_{-2^{I0}}^{2^{I0}} φ(t) |A_χψ(t)| |B_χψ(t)| dt`
is `≪ CLS √(αβ) 2B (4√M√K + 8K'√s(√M+√K) + 8 R0 s (I0+1))`: the `T`-dependence of `ls_block`
is replaced by the number of dyadic layers.
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH
namespace CoreLam

open Classical in
/-- The weighted inner sum. -/
def YsumW (s M K : ℕ) (T1 : ℝ) (φ : ℝ → ℝ) (a b : ℕ → ℂ) (r : ℕ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    ∑ ψ : DirichletCharacter ℂ s,
      ∫ t in (-T1)..T1, φ t * (‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖)

open Classical in
theorem YsumW_le (s M K : ℕ) (φ : ℝ → ℝ) (hφc : Continuous φ) (B : ℝ) (hB : 1 ≤ B)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2) (hφB : ∀ t, φ t ≤ B / (1 + |t|))
    (a b : ℕ → ℂ) (I0 : ℕ) (r : ℕ) :
    YsumW s M K ((2 : ℝ) ^ I0) φ a b r ≤
      ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) * Ysum s M K ((2 : ℝ) ^ i) a b r := by
  unfold YsumW Ysum
  have hl : ∀ (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s),
      ∫ t in (-((2 : ℝ) ^ I0))..((2 : ℝ) ^ I0), φ t * (‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖)
      ≤ ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          ∫ t in (-((2 : ℝ) ^ i))..((2 : ℝ) ^ i), ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖ := by
    intro χ ψ
    exact MellinG.layer_bound
      (f := fun t => ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖)
      ((continuous_dirPoly M a χ ψ).norm.mul (continuous_dirPoly K b χ ψ).norm)
      (fun t => by positivity) hφc hB hφ0 hφ1 hφB I0
  calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        ∑ ψ : DirichletCharacter ℂ s, ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          ∫ t in (-((2 : ℝ) ^ i))..((2 : ℝ) ^ i), ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖ :=
        Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hl χ ψ
    _ = ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) * ∑ χ ∈ (Finset.univ : Finset
          (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ s,
          ∫ t in (-((2 : ℝ) ^ i))..((2 : ℝ) ^ i), ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun χ _ => Finset.sum_comm)]
        exact Finset.sum_comm

open Classical in
/-- **Weighted dyadic large sieve.** -/
theorem ls_block_w (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s R0 M K : ℕ) (I0 : ℕ)
    (hs : 1 ≤ s) (hR0 : 1 ≤ R0) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (B : ℝ) (hB : 1 ≤ B)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2) (hφB : ∀ t, φ t ≤ B / (1 + |t|)) :
    ∑ r ∈ (Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s),
        (1 / (Nat.totient r : ℝ)) * YsumW s M K ((2 : ℝ) ^ I0) φ a b r
      ≤ CLS * Real.sqrt (α * β) * ((I0 + 1) * (4 * (Real.sqrt M * Real.sqrt K)
          + 4 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * B) * (Real.sqrt M + Real.sqrt K)
          + 16 * R0 * s * B)) := by
  set Rs := (Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s) with hRs
  have hw : ∀ r : ℕ, 0 ≤ (1 / (Nat.totient r : ℝ)) := fun r => by positivity
  have h1 : ∀ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * YsumW s M K ((2 : ℝ) ^ I0) φ a b r ≤
      ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ((1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r) := by
    intro r _
    calc _ ≤ (1 / (Nat.totient r : ℝ)) * ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          Ysum s M K ((2 : ℝ) ^ i) a b r :=
          mul_le_mul_of_nonneg_left (YsumW_le s M K φ hφc B hB hφ0 hφ1 hφB a b I0 r) (hw r)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc _ ≤ ∑ r ∈ Rs, ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ((1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r) :=
        Finset.sum_le_sum h1
    _ = ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) * (CLS * Real.sqrt (α * β) *
          (2 * (Real.sqrt M * Real.sqrt K)
          + 2 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * (2 : ℝ) ^ i) *
              (Real.sqrt M + Real.sqrt K) + 8 * R0 * (s * (2 : ℝ) ^ i))) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ls_block CLS hCLS hLS s R0 M K ((2 : ℝ) ^ i) hs hR0 hM hK
          (one_le_pow₀ (by norm_num)) a b α β hα0 hβ0 hα hβ
    _ = CLS * Real.sqrt (α * β) * ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          (2 * (Real.sqrt M * Real.sqrt K)
          + 2 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * (2 : ℝ) ^ i) *
              (Real.sqrt M + Real.sqrt K) + 8 * R0 * (s * (2 : ℝ) ^ i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact MellinG.arith_dyadic2 B _ _ _ _ _ hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          (by positivity) (by positivity) (by positivity) I0

end CoreLam
end DigitSums.H1.SH
