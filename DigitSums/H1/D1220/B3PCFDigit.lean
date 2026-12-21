import DigitSums.H1.D1220.B3PCFCell

/-!
# D1220 / (b3): PCF-2 (mass of a digit indicator on the cell)

For `k ↦ 1_{(k / b^e) mod b = c}` (`c < b`) on `ℤ/D`, `D = r0 b^(e+1)`: `Σ_h |ĝ(h)| ≤ r0 (2 + log D)`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem digit_as_arcs (b e r0 c k : ℕ) (hb : 0 < b) (hr : 0 < r0) (hc : c < b) :
    (if (k / b ^ e) % b = c then (1 : ℂ) else 0) =
      ∑ s ∈ range r0, (1 : ℂ) * (if (s * b ^ (e + 1) + c * b ^ e) ≤ k % (r0 * b ^ (e + 1)) ∧
        k % (r0 * b ^ (e + 1)) < (s * b ^ (e + 1) + c * b ^ e) + b ^ e then (1 : ℂ) else 0) := by
  set P := b ^ e with hP
  have hPpos : 0 < P := pow_pos hb e
  have hQ : b ^ (e + 1) = P * b := by rw [hP, pow_succ]
  rw [hQ]
  set Q := P * b with hQd
  have hQpos : 0 < Q := Nat.mul_pos hPpos hb
  have hcP : c * P + P ≤ Q := by
    have : (c + 1) * P ≤ b * P := Nat.mul_le_mul_right _ hc
    rw [hQd]; nlinarith
  have hD : k % (r0 * Q) = k % Q + Q * ((k / Q) % r0) := by
    rw [Nat.mul_comm r0 Q]; exact Nat.mod_mul
  have hu : k % Q < Q := Nat.mod_lt _ hQpos
  have hs0 : (k / Q) % r0 < r0 := Nat.mod_lt _ hr
  have hdig : (k / P) % b = c ↔ c * P ≤ k % Q ∧ k % Q < c * P + P := by
    have h1 : k % Q = k % P + P * ((k / P) % b) := by rw [hQd]; exact Nat.mod_mul
    have h2 : k % P < P := Nat.mod_lt _ hPpos
    set d := (k / P) % b
    rw [h1]
    constructor
    · rintro rfl
      constructor
      · rw [Nat.mul_comm d P]; exact Nat.le_add_left _ _
      · rw [Nat.mul_comm d P]; omega
    · rintro ⟨x, y⟩
      have : d = c := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · have : P * (d + 1) ≤ P * c := Nat.mul_le_mul_left _ hl
          have e1 : P * (d + 1) = P * d + P := by ring
          have e2 : P * c = c * P := by ring
          omega
        · have : P * (c + 1) ≤ P * d := Nat.mul_le_mul_left _ hl
          have e1 : P * (c + 1) = c * P + P := by ring
          omega
      exact this
  rw [hD]
  set u := k % Q
  set s0 := (k / Q) % r0
  have hterm : ∀ s ∈ range r0, (1 : ℂ) * (if (s * Q + c * P) ≤ u + Q * s0 ∧ u + Q * s0 < (s * Q + c * P) + P then (1 : ℂ) else 0)
      = if s = s0 then (if c * P ≤ u ∧ u < c * P + P then (1 : ℂ) else 0) else 0 := by
    intro s hs
    rw [one_mul]
    by_cases hss : s = s0
    · rw [if_pos hss, hss]
      have : (s0 * Q + c * P ≤ u + Q * s0 ∧ u + Q * s0 < s0 * Q + c * P + P) ↔ (c * P ≤ u ∧ u < c * P + P) := by
        constructor <;> rintro ⟨x, y⟩ <;> constructor <;> nlinarith
      exact if_congr this rfl rfl
    · rw [if_neg hss, if_neg]
      rintro ⟨x, y⟩
      rcases Nat.lt_or_gt_of_ne hss with hl | hl
      · have : (s + 1) * Q ≤ s0 * Q := Nat.mul_le_mul_right _ hl
        nlinarith
      · have : (s0 + 1) * Q ≤ s * Q := Nat.mul_le_mul_right _ hl
        nlinarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range r0) s0, if_pos (Finset.mem_range.mpr hs0)]
  have := hdig
  by_cases hh : (k / P) % b = c
  · rw [if_pos hh, if_pos (hdig.mp hh)]
  · rw [if_neg hh, if_neg (fun x => hh (hdig.mpr x))]

theorem digit_mass (b e r0 c : ℕ) (hb : 0 < b) (hr : 0 < r0) (hc : c < b) :
    ∑ h ∈ range (r0 * b ^ (e + 1)),
        ‖dftCoef (r0 * b ^ (e + 1)) (fun k => if (k / b ^ e) % b = c then (1 : ℂ) else 0) h‖
      ≤ r0 * (2 + Real.log ((r0 * b ^ (e + 1) : ℕ) : ℝ)) := by
  have hD : 0 < r0 * b ^ (e + 1) := Nat.mul_pos hr (pow_pos hb _)
  have hfun : (fun k => if (k / b ^ e) % b = c then (1 : ℂ) else 0) = fun t => ∑ s ∈ range r0, (1 : ℂ) *
      (if (s * b ^ (e + 1) + c * b ^ e) ≤ t % (r0 * b ^ (e + 1)) ∧
        t % (r0 * b ^ (e + 1)) < (s * b ^ (e + 1) + c * b ^ e) + b ^ e then (1 : ℂ) else 0) :=
    funext fun k => digit_as_arcs b e r0 c k hb hr hc
  rw [hfun]
  have := step_mass (range r0) (r0 * b ^ (e + 1)) hD (fun _ => (1 : ℂ))
    (fun s => s * b ^ (e + 1) + c * b ^ e) (fun _ => b ^ e) (by
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have h1 : b ^ (e + 1) = b ^ e * b := pow_succ _ _
      have h2 : (c + 1) * b ^ e ≤ b * b ^ e := Nat.mul_le_mul_right _ hc
      have h3 : (s + 1) * b ^ (e + 1) ≤ r0 * b ^ (e + 1) := Nat.mul_le_mul_right _ hs'
      nlinarith)
  simpa using this

end D1220.B3
