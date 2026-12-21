import DigitSums.H1.D1220.B3PCFL24

/-!
# D1220 / (b3): Q13198, the Fejér order `J = ⌊s/(2ρ)⌋` (`s = M_F^{1/2}`, `ρ = r0 b`) and its properties
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem J_facts (s ρ : ℝ) (hρ : 2 ≤ ρ) (hs : 4 * ρ ≤ s) :
    1 ≤ ⌊s / (2 * ρ)⌋₊ ∧ (⌊s / (2 * ρ)⌋₊ : ℝ) ≤ s / (2 * ρ) ∧ 1 / (⌊s / (2 * ρ)⌋₊ : ℝ) ≤ 4 * ρ / s := by
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  have hy : 2 ≤ s / (2 * ρ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hfl := Nat.floor_le (show 0 ≤ s / (2 * ρ) by positivity)
  have hlt := Nat.lt_floor_add_one (s / (2 * ρ))
  have h1 : (1 : ℝ) ≤ ⌊s / (2 * ρ)⌋₊ := by linarith
  refine ⟨by exact_mod_cast h1, hfl, ?_⟩
  have hJ0 : (0 : ℝ) < ⌊s / (2 * ρ)⌋₊ := by linarith
  rw [div_le_div_iff₀ hJ0 hs0]
  have : s / (2 * ρ) ≤ 2 * ⌊s / (2 * ρ)⌋₊ := by linarith
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

theorem J_le_D (s : ℝ) (hs : 0 ≤ s) (r0 b D : ℕ) (hρ : 1 ≤ r0 * b) (h : ⌊s⌋₊ < r0 * (b * D)) :
    ⌊s / (2 * ((r0 : ℝ) * b))⌋₊ ≤ D := by
  have hρR : (1 : ℝ) ≤ (r0 : ℝ) * b := by exact_mod_cast hρ
  have h1 : s < ((r0 * (b * D) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one s
    have h2 : ((⌊s⌋₊ : ℕ) : ℝ) + 1 ≤ ((r0 * (b * D) : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  push_cast at h1
  have h3 : s / (2 * ((r0 : ℝ) * b)) ≤ D := by
    rw [div_le_iff₀ (by positivity)]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith
  exact Nat.floor_le_of_le h3

theorem eta_le (s : ℝ) (hs : 0 < s) (ρ : ℝ) (hρ : 0 < ρ) (J : ℕ) (hJ : 1 ≤ J)
    (hJs : (J : ℝ) ≤ s / (2 * ρ)) : ρ * s⁻¹ ≤ 1 / (2 * (J : ℝ)) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hJs
  field_simp
  nlinarith

end D1220.B3
