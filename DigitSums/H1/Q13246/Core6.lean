import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- termwise: `g(k,u) = 1/(k+u)² + 1/(k-u)²` is increasing in `u ∈ [0,k)`. -/
theorem g_mono (k : ℝ) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < k) :
    1 / (k + u) ^ 2 + 1 / (k - u) ^ 2 ≤ 1 / (k + v) ^ 2 + 1 / (k - v) ^ 2 := by
  have hk : 0 < k := by linarith
  have hu' : u < k := by linarith
  have e : ∀ w : ℝ, 0 ≤ w → w < k → 1 / (k + w) ^ 2 + 1 / (k - w) ^ 2 =
      2 * (k ^ 2 + w ^ 2) / (k ^ 2 - w ^ 2) ^ 2 := by
    intro w hw0 hwk
    have h1 : 0 < k + w := by linarith
    have h2 : 0 < k - w := by linarith
    have : k ^ 2 - w ^ 2 = (k - w) * (k + w) := by ring
    rw [this]; field_simp; ring
  rw [e u hu hu', e v (le_trans hu huv) hv]
  have hs : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
  have hA : 0 < k ^ 2 - u ^ 2 := by nlinarith
  have hB : 0 < k ^ 2 - v ^ 2 := by nlinarith [le_trans hu huv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  set A := k ^ 2
  set s := u ^ 2
  set s' := v ^ 2
  have hsA : s < A := by linarith
  have hs'A : s' < A := by linarith
  have hs0 : 0 ≤ s := by positivity
  have key : 0 ≤ (s' - s) * (3 * A ^ 2 - A * (s + s') - s * s') := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_pos (sub_pos.2 hsA) (sub_pos.2 hs'A)]
  nlinarith [key]


theorem nonint_of_unit (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : ∀ k : ℤ, u ≠ k := by
  intro k hk
  have h1 : (0 : ℝ) < k := by rw [← hk]; exact hu0
  have h2 : (k : ℝ) < 1 := by rw [← hk]; exact hu1
  have : 0 < k := by exact_mod_cast h1
  have : k < 1 := by exact_mod_cast h2
  omega

theorem psi_hasSum (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) + u) ^ 2 + 1 / (((n : ℝ) + 1) - u) ^ 2)
      (π ^ 2 / Real.sin (π * u) ^ 2 - 1 / u ^ 2) := by
  have hE := euler_sq u (nonint_of_unit u hu0 hu1)
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun k : ℤ => 1 / (u + (k : ℝ)) ^ 2 := ⟨_, rfl⟩
  rw [← hf] at hE
  have hsum : Summable f := hE.summable
  have ha : HasSum (fun n : ℕ => f (n : ℤ)) (∑' n : ℕ, f (n : ℤ)) :=
    (hsum.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective).hasSum
  have hb : HasSum (fun n : ℕ => f (-((n : ℤ) + 1))) (∑' n : ℕ, f (-((n : ℤ) + 1))) :=
    (hsum.comp_injective (i := fun n : ℕ => (-((n : ℤ) + 1) : ℤ))
      (fun a b h => by simpa using h)).hasSum
  have hab := HasSum.of_nat_of_neg_add_one ha hb
  have hEq := hab.unique hE
  have ha1 : HasSum (fun n : ℕ => f ((n + 1 : ℕ) : ℤ))
      ((∑' n : ℕ, f (n : ℤ)) - ∑ i ∈ Finset.range 1, f (i : ℤ)) := (hasSum_nat_add_iff' 1).2 ha
  have hsum2 := ha1.add hb
  have hfun : (fun n : ℕ => 1 / (((n : ℝ) + 1) + u) ^ 2 + 1 / (((n : ℝ) + 1) - u) ^ 2) =
      fun n : ℕ => f ((n + 1 : ℕ) : ℤ) + f (-((n : ℤ) + 1)) := by
    funext n
    rw [hf]
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_neg]
    have h1 : (u + ((n : ℝ) + 1)) ^ 2 = (((n : ℝ) + 1) + u) ^ 2 := by ring
    have h2 : (u + -((n : ℝ) + 1)) ^ 2 = (((n : ℝ) + 1) - u) ^ 2 := by ring
    rw [h1, h2]
  have hval : π ^ 2 / Real.sin (π * u) ^ 2 - 1 / u ^ 2 =
      ((∑' n : ℕ, f (n : ℤ)) - ∑ i ∈ Finset.range 1, f (i : ℤ)) +
        ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
    have h0 : ∑ i ∈ Finset.range 1, f (i : ℤ) = 1 / u ^ 2 := by
      simp [hf]
    rw [h0]; linarith
  rw [hfun, hval]
  exact hsum2


theorem one_sub_q0_le (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    1 - qk u 0 ≤ (1 - 4 / π ^ 2) * Real.sin (π * u) ^ 2 := by
  have hpi := Real.pi_pos
  have hu1 : u < 1 := by linarith
  have h1 := psi_hasSum u hu0 hu1
  have h2 := psi_hasSum (1 / 2) (by norm_num) (by norm_num)
  have hle : (π ^ 2 / Real.sin (π * u) ^ 2 - 1 / u ^ 2) ≤
      π ^ 2 / Real.sin (π * (1 / 2)) ^ 2 - 1 / (1 / 2) ^ 2 := by
    refine hasSum_le (fun n => ?_) h1 h2
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have := g_mono ((n : ℝ) + 1) u (1 / 2) hu0.le hu (by linarith)
    simpa [add_comm] using this
  have hsin : Real.sin (π * (1 / 2)) = 1 := by
    rw [show π * (1 / 2) = π / 2 by ring]; exact Real.sin_pi_div_two
  rw [hsin] at hle
  have hz : 0 < Real.sin (π * u) ^ 2 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π * u) (by positivity) (by nlinarith)
    positivity
  unfold qk
  simp only [Int.cast_zero, add_zero]
  set z := Real.sin (π * u) ^ 2
  have e1 : z / (π ^ 2 * u ^ 2) = z * (1 / u ^ 2) / π ^ 2 := by field_simp
  have key : 1 - z * (1 / u ^ 2) / π ^ 2 ≤ z * (π ^ 2 - 4) / π ^ 2 := by
    have := mul_le_mul_of_nonneg_left hle (le_of_lt (by positivity : 0 < z / π ^ 2))
    have e2 : z / π ^ 2 * (π ^ 2 / z - 1 / u ^ 2) = 1 - z * (1 / u ^ 2) / π ^ 2 := by
      field_simp
    have e3 : z / π ^ 2 * (π ^ 2 / 1 ^ 2 - 1 / (1 / 2) ^ 2) = z * (π ^ 2 - 4) / π ^ 2 := by
      field_simp; ring
    rw [e2, e3] at this
    exact this
  rw [e1]
  have e4 : z * (π ^ 2 - 4) / π ^ 2 = (1 - 4 / π ^ 2) * z := by field_simp
  rw [e4] at key
  exact key

end DigitSums.H1.Q13246
end
