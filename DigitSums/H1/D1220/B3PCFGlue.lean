import DigitSums.H1.D1220.B3PCFDigit
import DigitSums.H1.D1220.B3PCFStruct2

/-!
# D1220 / (b3): PCF-2 glue, the exact cell expansion of each factor of `eval_struct2`

For `m` in the cell (`m % b^l = rz`), `k = m / b^l`, `E = b^(j-l)`, the factor
`facFn2 b r0 P (m / (r0 b^j))` is a `D`-periodic function of `k` with `D = E` (saw), `D = b E'` (digit),
`D = r0 E` (step), hence an exact trigonometric sum `evalT Θ m` with `ℓ¹` mass `O(r0 (1 + log D))`
and frequencies `c / (r0 b^j)`, `c < r0 b^(j-l)`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem dftCoef_const_mul (D : ℕ) (c : ℂ) (g : ℕ → ℂ) (h : ℕ) :
    dftCoef D (fun t => c * g t) h = c * dftCoef D g h := by
  unfold dftCoef
  have : (∑ t ∈ range D, c * g t * ep (-((h : ℝ) * t / D))) =
      c * ∑ t ∈ range D, g t * ep (-((h : ℝ) * t / D)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [this]; ring

theorem dftCoef_zero (D : ℕ) (h : ℕ) : dftCoef D (fun _ => (0 : ℂ)) h = 0 := by
  simp [dftCoef]

theorem arc_iff (E r0 k s : ℕ) (hE : 0 < E) (hr : 0 < r0) :
    (s * E ≤ k % (r0 * E) ∧ k % (r0 * E) < s * E + E) ↔ s = (k / E) % r0 := by
  have h1 : k % (r0 * E) = k % E + E * ((k / E) % r0) := by
    rw [Nat.mul_comm r0 E]; exact Nat.mod_mul
  have h2 : k % E < E := Nat.mod_lt _ hE
  rw [h1]
  set u := k % E
  set s0 := (k / E) % r0
  constructor
  · rintro ⟨x, y⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have : (s + 1) * E ≤ s0 * E := Nat.mul_le_mul_right _ hl
      nlinarith
    · have : (s0 + 1) * E ≤ s * E := Nat.mul_le_mul_right _ hl
      nlinarith
  · rintro rfl
    constructor <;> nlinarith

/-- step factor as an arc combination (a function of `k`, `D = r0 E`). -/
noncomputable def stpSeq (E r0 : ℕ) (v : ℤ) (k : ℕ) : ℂ :=
  ∑ s ∈ range r0, ep (-(v : ℝ) * s / r0) *
    (if s * E ≤ k % (r0 * E) ∧ k % (r0 * E) < s * E + E then (1 : ℂ) else 0)

theorem stpSeq_eq (E r0 : ℕ) (v : ℤ) (hE : 0 < E) (hr : 0 < r0) (k : ℕ) :
    stpSeq E r0 v k = ep (-(v : ℝ) * (((k / E) % r0 : ℕ) : ℝ) / r0) := by
  unfold stpSeq
  have hs0 : (k / E) % r0 < r0 := Nat.mod_lt _ hr
  have : ∀ s ∈ range r0, ep (-(v : ℝ) * s / r0) *
      (if s * E ≤ k % (r0 * E) ∧ k % (r0 * E) < s * E + E then (1 : ℂ) else 0) =
      if s = (k / E) % r0 then ep (-(v : ℝ) * s / r0) else 0 := by
    intro s _
    by_cases hs : s = (k / E) % r0
    · rw [if_pos hs, if_pos ((arc_iff E r0 k s hE hr).mpr hs), mul_one]
    · rw [if_neg hs, if_neg (fun h => hs ((arc_iff E r0 k s hE hr).mp h)), mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range r0) ((k / E) % r0),
    if_pos (Finset.mem_range.mpr hs0)]

theorem stpSeq_mass (E r0 : ℕ) (v : ℤ) (hE : 0 < E) (hr : 0 < r0) :
    ∑ h ∈ range (r0 * E), ‖dftCoef (r0 * E) (stpSeq E r0 v) h‖ ≤ r0 * (2 + Real.log ((r0 * E : ℕ) : ℝ)) := by
  have hD : 0 < r0 * E := Nat.mul_pos hr hE
  have := step_mass (range r0) (r0 * E) hD (fun s => ep (-(v : ℝ) * s / r0)) (fun s => s * E) (fun _ => E) (by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have : (s + 1) * E ≤ r0 * E := Nat.mul_le_mul_right _ hs'
    nlinarith)
  have e : ∑ s ∈ range r0, ‖ep (-(v : ℝ) * s / r0)‖ = r0 := by simp [norm_ep]
  rw [e] at this
  exact this

theorem stpSeq_periodic (E r0 : ℕ) (v : ℤ) (k : ℕ) : stpSeq E r0 v (k + r0 * E) = stpSeq E r0 v k := by
  unfold stpSeq
  simp only [Nat.add_mod_right]

/-- saw factor as a sequence in `k`. -/
noncomputable def sawSeq (E : ℕ) (w : ℝ) (k : ℕ) : ℂ := ep (w * ((k % E : ℕ) : ℝ) / E)

theorem sawSeq_periodic (E : ℕ) (w : ℝ) (k : ℕ) : sawSeq E w (k + E) = sawSeq E w k := by
  unfold sawSeq; simp only [Nat.add_mod_right]

/-- digit factor as a sequence in `k`. -/
noncomputable def digSeq (b e c : ℕ) (k : ℕ) : ℂ := if (k / b ^ e) % b = c then 1 else 0

theorem digSeq_periodic (b e c : ℕ) (hb : 0 < b) (k : ℕ) :
    digSeq b e c (k + b ^ (e + 1)) = digSeq b e c k := by
  unfold digSeq
  have : (k + b ^ (e + 1)) / b ^ e = k / b ^ e + b := by
    rw [pow_succ, mul_comm (b ^ e) b, show k + b * b ^ e = k + b ^ e * b by ring]
    exact Nat.add_mul_div_left _ _ (pow_pos hb e)
  rw [this, Nat.add_mod_right]

end D1220.B3
