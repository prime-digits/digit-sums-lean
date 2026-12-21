import DigitSums.H1.D1220.B3PCFSaw
import DigitSums.H1.D1220.B3PCFProd

/-!
# D1220 / (b3): PCF-2 (cell expansion), from a `D`-periodic sequence in `k = m / B` to a trigonometric sum in `m`

`dftList B D rz Γ` is a list of (coefficient, frequency) with frequencies `h/(B D)`; on `m % B = rz`,
`evalT (dftList ..) m = Γ (m / B)`, and `massT (dftList ..) = Σ_h |Γ̂(h)|`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

noncomputable def dftList (B D rz : ℕ) (Γ : ℕ → ℂ) : List (ℂ × ℝ) :=
  (List.range D).map fun h =>
    (dftCoef D Γ h * ep (-((h : ℝ) * rz / ((B : ℝ) * D))), (h : ℝ) / ((B : ℝ) * D))

theorem list_range_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem massT_dftList (B D rz : ℕ) (Γ : ℕ → ℂ) :
    massT (dftList B D rz Γ) = ∑ h ∈ range D, ‖dftCoef D Γ h‖ := by
  unfold massT dftList
  rw [List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [Function.comp, norm_mul, norm_ep]

theorem freq_dftList (B D rz : ℕ) (Γ : ℕ → ℂ) :
    ∀ p ∈ dftList B D rz Γ, ∃ h : ℕ, p.2 = (h : ℝ) / ((B : ℝ) * D) := by
  intro p hp
  unfold dftList at hp
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨h, rfl⟩

theorem evalT_dftList (B D rz : ℕ) (hB : 0 < B) (hD : 0 < D) (Γ : ℕ → ℂ)
    (hΓ : ∀ k, Γ (k + D) = Γ k) (m : ℕ) (hm : m % B = rz) :
    evalT (dftList B D rz Γ) m = Γ (m / B) := by
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [dft_inv D hD Γ hΓ (m / B)]
  unfold evalT dftList
  rw [List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Function.comp]
  have hmR : (m : ℝ) = (B : ℝ) * ((m / B : ℕ) : ℝ) + rz := by
    have := Nat.div_add_mod m B
    rw [hm] at this
    exact_mod_cast this.symm
  rw [mul_assoc, ← ep_add]
  congr 2
  rw [hmR]; field_simp; ring

end D1220.B3
